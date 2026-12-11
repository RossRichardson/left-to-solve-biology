// Enumerate fixed-point-equivalent conjunctions near the relaxed order-11 example.
import assert from "node:assert/strict";

const n = 11;
const bit = (i) => 1 << i;
const value = (state, i) => (state >> i) & 1;
const masks = (...indices) => indices.reduce((mask, i) => mask | bit(i), 0);

// Coordinates: x0,x1,x2,x3,b0,a1,a2,b2,a3,b3,q. The six helper rows
// enforce x0=b0, x2=b2=a2, x3=b3=a3 at any putative fixed point.
const rows = Array.from({ length: n }, () => ({ high: 0, low: 0 }));
rows[1].high = bit(10);
rows[2].low = bit(5);
rows[3].low = masks(1, 10);
rows[4].high = bit(0);
rows[5].high = masks(1, 10);
rows[6].high = masks(2, 7);
rows[7].high = bit(2);
rows[8].high = masks(3, 9);
rows[9].high = bit(3);

const aliases0 = masks(0, 4);
const aliases2 = masks(2, 6, 7);
const aliases3 = masks(3, 8, 9);
const slots = [
  [0, aliases2], [0, aliases3], [1, aliases3], [2, aliases0],
  [3, aliases2], [10, aliases3], [10, aliases0],
];

function evalRow(i, state) {
  const { high, low } = rows[i];
  return Number((state & high) === high && !(state & low));
}

function image(state) {
  let result = 0;
  for (let i = 0; i < n; i++) result |= evalRow(i, state) << i;
  return result;
}

function countReducedFixedPoints() {
  let count = 0;
  for (let state = 0; state < 32; state++) {
    const [x0, x1, x2, x3, q] = Array.from({ length: 5 }, (_, i) => Boolean(value(state, i)));
    const outputs = [!x2 && !x3, !x3 && q, !x0 && !(x1 && q), !x1 && !x2 && !q, !x3 && !x0];
    if (outputs.every((out, i) => Number(out) === value(state, i))) count++;
  }
  return count;
}

function findNegativeCycle() {
  const outgoing = Array.from({ length: n }, () => []);
  for (const [target, { high, low }] of rows.entries()) {
    for (let source = 0; source < n; source++) {
      const input = bit(source);
      if ((high | low) & input) {
        outgoing[source].push({ target, negative: Number(Boolean(low & input)),
          high: high & ~input, low: low & ~input });
      }
    }
  }

  // Each simple cycle has a unique smallest vertex. Along its edges, all
  // side literals must hold simultaneously for the cycle to be local.
  for (let start = 0; start < n; start++) {
    const path = [start];
    function visit(source, used, high, low, parity) {
      for (const edge of outgoing[source]) {
        if (edge.target < start) continue;
        const nextHigh = high | edge.high;
        const nextLow = low | edge.low;
        if (nextHigh & nextLow) continue;
        const nextParity = parity ^ edge.negative;
        if (edge.target === start) {
          if (nextParity) return { cycle: [...path], state: nextHigh };
          continue;
        }
        if (used & bit(edge.target)) continue;
        path.push(edge.target);
        const found = visit(edge.target, used | bit(edge.target), nextHigh, nextLow, nextParity);
        if (found) return found;
        path.pop();
      }
      return null;
    }
    const found = visit(start, bit(start), 0, 0, 0);
    if (found) return found;
  }
  return null;
}

function replayCycle({ cycle, state }) {
  let parity = 0;
  for (let k = 0; k < cycle.length; k++) {
    const j = cycle[k];
    const i = cycle[(k + 1) % cycle.length];
    const before = evalRow(i, state);
    assert.notEqual(before, evalRow(i, state ^ bit(j)));
    parity ^= value(state, j) ^ before;
  }
  assert.equal(parity, 1);
}

// Independent verification for any survivor uses finite differences and
// reachability in the parity double cover at all 2^11 states.
function verifyAllStates() {
  const images = Array.from({ length: bit(n) }, (_, state) => image(state));
  for (const [state, before] of images.entries()) {
    assert.notEqual(before, state, "fixed point");
    const outgoing = Array.from({ length: n }, () => []);
    for (let j = 0; j < n; j++) {
      const changed = before ^ images[state ^ bit(j)];
      for (let i = 0; i < n; i++) {
        if (changed & bit(i)) outgoing[j].push([i, value(state, j) ^ value(before, i)]);
      }
    }
    for (let start = 0; start < n; start++) {
      const queue = [2 * start];
      const seen = new Set(queue);
      for (let k = 0; k < queue.length; k++) {
        const key = queue[k];
        for (const [target, sign] of outgoing[key >> 1]) {
          const next = 2 * target + ((key & 1) ^ sign);
          assert.notEqual(next, 2 * start + 1, "negative local walk");
          if (!seen.has(next)) {
            seen.add(next);
            queue.push(next);
          }
        }
      }
    }
  }
}

const result = { reducedFixedPoints: countReducedFixedPoints(),
  architectures: 0, negativeCyclesReplayed: 0, firstCycleLengths: {},
  verifiedWitnesses: [] };

function enumerate(slot) {
  if (slot === slots.length) {
    result.architectures++;
    const witness = findNegativeCycle();
    if (witness) {
      replayCycle(witness);
      result.negativeCyclesReplayed++;
      const length = witness.cycle.length;
      result.firstCycleLengths[length] = (result.firstCycleLengths[length] ?? 0) + 1;
    } else {
      verifyAllStates();
      result.verifiedWitnesses.push(rows.map(({ high, low }) => ({ high, low })));
    }
    return;
  }
  const [target, aliases] = slots[slot];
  const original = rows[target].low;
  assert.equal((rows[target].high | original) & aliases, 0);
  for (let subset = aliases; subset; subset = (subset - 1) & aliases) {
    rows[target].low = original | subset;
    enumerate(slot + 1);
  }
  rows[target].low = original;
}

enumerate(0);
assert.equal(result.reducedFixedPoints, 0);
assert.equal(result.architectures, 7 * 7 * 7 * 3 * 7 * 7 * 3);
assert.equal(result.negativeCyclesReplayed + result.verifiedWitnesses.length, result.architectures);
console.log(JSON.stringify(result, null, 2));
