/**
 * CacheLab Simulation Engine
 * Faithfully implements cache_demo.ipynb (Direct-Mapped, 2-Way Set-Associative LRU, Fully Associative LRU)
 * PLUS:
 *   - 4th Modern Policy: Fully Associative BRRIP / Distant-Insertion RRIP (Jaleel et al., ACM/IEEE ISCA 2010)
 *   - 3C Miss Classification: Compulsory, Capacity, Conflict (Hill & Smith, IEEE Trans. Computers 1989)
 *   - AMAT = HitTime + MissRate * MissPenalty (Hennessy & Patterson Ch. 2; Smith, ACM CSUR 1982)
 */
(function () {
  const PRESETS = {
    conflict: {
      id: 'conflict',
      title: 'Conflict Thrashing',
      subtitle: 'Addresses 0 & 4 map to Set 0 in Direct-Mapped (0% Hit Rate vs 66.7%)',
      sequence: [0, 4, 0, 4, 0, 4],
      cacheSize: 4
    },
    cyclic: {
      id: 'cyclic',
      title: 'Cyclic Thrashing (LRU Paradox)',
      subtitle: '5 items in 4-slot cache: Fully Assoc LRU collapses to 0%, while BRRIP (ISCA ’10) & Direct-Mapped hit 30%!',
      sequence: [0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
      cacheSize: 4
    },
    locality: {
      id: 'locality',
      title: 'Temporal & Spatial Locality',
      subtitle: 'Realistic hot-set reuse mixed with streaming addresses',
      sequence: [1, 2, 1, 3, 1, 2, 4, 1, 2, 5, 1, 2],
      cacheSize: 4
    }
  };

  function calcAMAT(hitRatio, hitTime, missPenalty) {
    return hitTime + (1.0 - hitRatio) * missPenalty;
  }

  // Classify each miss into 3C (Hill & Smith, IEEE TC 1989):
  // - Compulsory: first-ever access to this address
  // - Capacity: would also miss in an equal-size Fully Associative LRU cache (for non-compulsory misses)
  // - Conflict: hits in Fully Associative LRU, but misses due to limited associativity
  function simulateAll(sequence, cacheSize = 4, hitTime = 1, missPenalty = 10) {
    const size = Math.max(2, parseInt(cacheSize, 10) || 4);
    const total = sequence.length;
    const seenGlobal = new Set();
    const isCompulsoryStep = sequence.map(addr => {
      if (!seenGlobal.has(addr)) { seenGlobal.add(addr); return true; }
      return false;
    });

    // 1. Direct-Mapped Cache
    const dmSlots = new Array(size).fill(null);
    const dmSteps = [];
    let dmHits = 0;

    // 2. 2-Way Set-Associative (LRU per set)
    const ways = (size >= 2 && size % 2 === 0) ? 2 : 1;
    const numSets = Math.max(1, Math.floor(size / ways));
    const saSets = Array.from({ length: numSets }, () => []); // LRU at index 0, MRU at end
    const saSteps = [];
    let saHits = 0;

    // 3. Fully Associative (LRU)
    const faOrder = []; // LRU at index 0, MRU at end
    const faSteps = [];
    let faHits = 0;

    // 4. Fully Associative BRRIP (Distant-Insertion RRIP, Jaleel et al. ISCA 2010)
    // 2-bit RRPV (0..3): Insert new blocks at distant RRPV=3 (scan/thrash resistant);
    // On HIT, promote RRPV -> 0 (near-immediate re-reference). On MISS when full, evict first RRPV==3.
    const rripSlots = []; // array of { addr, rrpv }
    const rripSteps = [];
    let rripHits = 0;

    for (let i = 0; i < total; i++) {
      const addr = sequence[i];
      const compulsory = isCompulsoryStep[i];

      // --- Policy 3: Fully Associative LRU (run first to anchor 3C Capacity vs Conflict) ---
      let faHit = false, faEvicted = null, faSlotIdx = -1;
      const faPos = faOrder.indexOf(addr);
      if (faPos !== -1) {
        faHit = true;
        faHits++;
        faOrder.splice(faPos, 1);
        faOrder.push(addr);
        faSlotIdx = faOrder.length - 1;
      } else {
        if (faOrder.length >= size) faEvicted = faOrder.shift();
        faOrder.push(addr);
        faSlotIdx = faOrder.length - 1;
      }
      const faMissType = faHit ? null : (compulsory ? 'Compulsory' : 'Capacity');
      const faFlat = Array.from({ length: size }, (_, k) => (k < faOrder.length ? faOrder[k] : null));
      faSteps.push({
        step: i + 1, addr, hit: faHit, setIdx: 0, slotIdx: faSlotIdx, evicted: faEvicted,
        missType: faMissType, slots: faFlat,
        hitsSoFar: faHits, hitRatePct: (faHits / (i + 1)) * 100
      });

      // --- Policy 1: Direct-Mapped ---
      const dmIdx = ((addr % size) + size) % size;
      let dmHit = false, dmEvicted = null;
      if (dmSlots[dmIdx] === addr) {
        dmHit = true;
        dmHits++;
      } else {
        if (dmSlots[dmIdx] !== null) dmEvicted = dmSlots[dmIdx];
        dmSlots[dmIdx] = addr;
      }
      const dmMissType = dmHit ? null : (compulsory ? 'Compulsory' : (faHit ? 'Conflict' : 'Capacity'));
      dmSteps.push({
        step: i + 1, addr, hit: dmHit, setIdx: dmIdx, slotIdx: dmIdx, evicted: dmEvicted,
        missType: dmMissType, slots: dmSlots.slice(),
        hitsSoFar: dmHits, hitRatePct: (dmHits / (i + 1)) * 100
      });

      // --- Policy 2: 2-Way Set-Associative (LRU) ---
      const sIdx = ((addr % numSets) + numSets) % numSets;
      const bucket = saSets[sIdx];
      let saHit = false, saEvicted = null;
      const saPos = bucket.indexOf(addr);
      if (saPos !== -1) {
        saHit = true;
        saHits++;
        bucket.splice(saPos, 1);
        bucket.push(addr);
      } else {
        if (bucket.length >= ways) saEvicted = bucket.shift();
        bucket.push(addr);
      }
      const saMissType = saHit ? null : (compulsory ? 'Compulsory' : (faHit ? 'Conflict' : 'Capacity'));
      // Flatten sets into `size` visual slots
      const saFlat = [];
      for (let s = 0; s < numSets; s++) {
        for (let w = 0; w < ways; w++) {
          saFlat.push(w < saSets[s].length ? saSets[s][w] : null);
        }
      }
      const activeSlotInFlat = sIdx * ways + (bucket.length - 1);
      saSteps.push({
        step: i + 1, addr, hit: saHit, setIdx: sIdx, slotIdx: activeSlotInFlat, evicted: saEvicted,
        missType: saMissType, slots: saFlat,
        hitsSoFar: saHits, hitRatePct: (saHits / (i + 1)) * 100
      });

      // --- Policy 4: Fully Associative BRRIP (Jaleel et al., ISCA 2010) ---
      let rripHit = false, rripEvicted = null, rripSlotIdx = -1;
      const rPos = rripSlots.findIndex(x => x.addr === addr);
      if (rPos !== -1) {
        rripHit = true;
        rripHits++;
        rripSlots[rPos].rrpv = 0; // Promote to near-immediate re-reference
        rripSlotIdx = rPos;
      } else {
        if (rripSlots.length < size) {
          rripSlots.push({ addr, rrpv: 3 }); // Distant insertion (scan/thrash resistant)
          rripSlotIdx = rripSlots.length - 1;
        } else {
          // Find first slot with RRPV == 3; if none, age all until one hits 3
          let victim = rripSlots.findIndex(x => x.rrpv >= 3);
          while (victim === -1) {
            for (let k = 0; k < rripSlots.length; k++) rripSlots[k].rrpv = Math.min(3, rripSlots[k].rrpv + 1);
            victim = rripSlots.findIndex(x => x.rrpv >= 3);
          }
          rripEvicted = rripSlots[victim].addr;
          rripSlots[victim] = { addr, rrpv: 3 };
          rripSlotIdx = victim;
        }
      }
      const rripMissType = rripHit ? null : (compulsory ? 'Compulsory' : 'Capacity');
      const rripFlat = Array.from({ length: size }, (_, k) => (k < rripSlots.length ? rripSlots[k].addr : null));
      const rripMeta = Array.from({ length: size }, (_, k) => (k < rripSlots.length ? rripSlots[k].rrpv : null));
      rripSteps.push({
        step: i + 1, addr, hit: rripHit, setIdx: 0, slotIdx: rripSlotIdx, evicted: rripEvicted,
        missType: rripMissType, slots: rripFlat, rrpv: rripMeta,
        hitsSoFar: rripHits, hitRatePct: (rripHits / (i + 1)) * 100
      });
    }

    function summarize(id, name, shortName, color, steps, hits, insight) {
      const misses = total - hits;
      const ratio = total > 0 ? hits / total : 0;
      const amat = calcAMAT(ratio, hitTime, missPenalty);
      const counts3C = { Compulsory: 0, Capacity: 0, Conflict: 0 };
      steps.forEach(st => { if (st.missType) counts3C[st.missType]++; });
      return {
        id, name, shortName, color, steps, hits, misses,
        hitRatePct: ratio * 100,
        amat,
        totalCycles: hits * hitTime + misses * (hitTime + missPenalty),
        counts3C,
        insight
      };
    }

    const policies = {
      dm: summarize(
        'dm', 'Direct-Mapped', 'Direct-Map', '#ff4f1f', dmSteps, dmHits,
        `Maps each address rigidly to Set = Addr % ${size}. Fast & cheap hardware, but suffers severe Conflict Misses when two active addresses collide on the same index (Hill & Smith, IEEE TC ’89).`
      ),
      sa: summarize(
        'sa', `${ways}-Way Set-Associative (LRU)`, `${ways}-Way SA`, '#0284c7', saSteps, saHits,
        `Splits ${size} slots into ${numSets} sets of ${ways} ways with per-set LRU. Eliminates most 2-way conflict collisions with modest tag-comparator cost (Smith, ACM CSUR ’82).`
      ),
      fa: summarize(
        'fa', 'Fully Associative (LRU)', 'FA · LRU', '#7c5dfa', faSteps, faHits,
        `Any block fits in any slot (zero Conflict Misses). However, pure LRU collapses to 0% Hit Rate under Cyclic Thrashing when working set = Cache Size + 1!`
      ),
      rrip: summarize(
        'rrip', 'Fully Associative (BRRIP · ISCA ’10)', 'FA · BRRIP', '#10b981', rripSteps, rripHits,
        `Bimodal Re-Reference Interval Prediction (Jaleel et al., ISCA 2010): inserts new lines at distant RRPV=3 and promotes hits to RRPV=0 — defeating BOTH Conflict Thrashing and Cyclic Thrashing!`
      )
    };

    return { sequence, cacheSize: size, hitTime, missPenalty, total, ways, numSets, policies };
  }

  window.CACHE_ENGINE = { PRESETS, simulateAll, calcAMAT };
})();
