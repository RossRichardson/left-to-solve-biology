import assert from "node:assert/strict";

const q = 10;
const inputs = 1 << q;
const allLiterals = (1 << (2 * q)) - 1;
const strand = (j) => (j < 4 ? j : (j - 4) >> 1);
const literalBit = (j, sign) => 1 << (2 * j + sign);
const valueAt = (x, j) => (x >> j) & 1;

function ruetRows() {
  const rows = Array.from({ length: 12 }, () => []);
  for (let i = 0; i < 4; i++) {
    const a = 4 + 2 * i;
    const b = a + 1;
    rows[a] = [[i, 1], [b, 1]];
    rows[b] = [[i, 1]];
    rows[(i + 1) % 4].push([a, 0]);
    rows[(i + 2) % 4].push([i, 0], [b, 0]);
  }
  return rows;
}

function rowMasks(rows) {
  return rows.map((row) => row.reduce(([high, low], [j, b]) => [
    high | (b << j), low | ((1 - b) << j),
  ], [0, 0]));
}

function matches(x, high, low) {
  return (x & high) === high && !(x & low);
}

function guardedArcs(rows, masks) {
  const outgoing = Array.from({ length: q + 1 }, () => []);
  for (const [i, row] of rows.entries()) {
    for (const [j, b] of row) {
      outgoing[j].push([i, 1 - b, masks[i][0] & ~(1 << j), masks[i][1] & ~(1 << j)]);
    }
  }
  return outgoing;
}

function baseHasNegativeCycle(rows) {
  const outgoing = guardedArcs(rows, rowMasks(rows));
  // Every simple cycle can be rotated to start at its smallest vertex.
  for (let start = 0; start < q; start++) {
    function visit(j, used, high, low, parity) {
      for (const [i, sign, edgeHigh, edgeLow] of outgoing[j]) {
        const nextHigh = high | edgeHigh;
        const nextLow = low | edgeLow;
        if (i < start || (nextHigh & nextLow)) continue;
        const nextParity = parity ^ sign;
        if (i === start) {
          if (nextParity) return true;
        } else if (!(used & (1 << i)) && visit(i, used | (1 << i), nextHigh, nextLow, nextParity)) {
          return true;
        }
      }
      return false;
    }
    if (visit(start, 1 << start, 0, 0, 0)) return true;
  }
  return false;
}

function architectures() {
  const original = ruetRows();
  const counts = { sharingAssignments: 0, contradictory: 0, duplicates: 0, distinct: 0,
    existingNegative: 0, survivors: 0 };
  const seen = new Set();
  const models = [];
  for (let u = 4; u < 12; u++) for (let v = u + 1; v < 12; v++) {
    if (strand(u) === strand(v)) continue;
    const old = original.map((_, i) => i).filter((i) => i !== u && i !== v);
    const index = new Map(old.map((j, i) => [j, i]));
    const uses = old.flatMap((dest, i) => original[dest].filter(([j]) => j === u || j === v)
      .map(([source, b]) => ({ i, source, b })));
    const retained = old.map((i) => original[i].filter(([j]) => j !== u && j !== v)
      .map(([j, b]) => [index.get(j), b]));

    for (let k = 0; k < 6 ** uses.length; k++) {
      const choices = uses.map((_, i) => Math.floor(k / 6 ** i) % 6);
      if (![u, v].every((j) => uses.some((use, i) => use.source === j && choices[i] >= 2))) continue;
      counts.sharingAssignments++;
      const maps = retained.map((row) => new Map(row));
      let valid = true;
      for (const [i, use] of uses.entries()) {
        const d = choices[i];
        const pieces = [];
        if (d === 1 || d >= 4) pieces.push([strand(use.source), use.b]);
        if (d >= 2) pieces.push([q, use.b ^ ((d - 2) & 1)]);
        for (const [j, b] of pieces) {
          if (maps[use.i].has(j) && maps[use.i].get(j) !== b) valid = false;
          maps[use.i].set(j, b);
        }
      }
      if (!valid) {
        counts.contradictory++;
        continue;
      }
      const rows = maps.map((row) => [...row].sort(([j], [k]) => j - k));
      const key = JSON.stringify(rows);
      if (seen.has(key)) {
        counts.duplicates++;
        continue;
      }
      seen.add(key);
      counts.distinct++;
      if (baseHasNegativeCycle(rows)) {
        counts.existingNegative++;
      } else {
        counts.survivors++;
        models.push({ u, v, choices, old, rows });
      }
    }
  }
  return { counts, models };
}

function extraGuards(models) {
  const result = [];
  const seen = new Set();
  for (const model of models) for (let i = 0; i < 4; i++) for (let b = 0; b < 2; b++) {
    if (model.rows[i].some(([j]) => j === q)) continue;
    const rows = model.rows.map((row, k) => k === i ? [...row, [q, b]] : row);
    const key = JSON.stringify(rows);
    if (seen.has(key)) continue;
    seen.add(key);
    // This may suppress old arcs and add q→i, which cannot lie on a base cycle.
    result.push({ ...model, rows });
  }
  return result;
}

function fixedPointBits(model, masks, fullCheck) {
  const states = [];
  const order = model.old.map((_, i) => i).slice(4).sort((i, j) =>
    (model.old[j] & 1) - (model.old[i] & 1));
  for (let core = 0; core < 16; core++) for (let b = 0; b < 2; b++) {
    let x = core | (b << q);
    for (const i of order) if (matches(x, ...masks[i])) x |= 1 << i;
    if (masks.slice(0, 4).every((row, i) => matches(x, ...row) === Boolean(valueAt(x, i)))) {
      states.push(x);
    }
  }
  if (fullCheck) {
    const brute = [];
    for (let x = 0; x < 2 * inputs; x++) {
      if (masks.every((row, i) => matches(x, ...row) === Boolean(valueAt(x, i)))) brute.push(x);
    }
    assert.deepEqual(states.slice().sort((a, b) => a - b), brute);
  }
  return states;
}

function updateImplications(outgoing) {
  const seen = new Set();
  for (let x = 0; x < 2 * inputs; x++) {
    let reached = 1 << (2 * q);
    const queue = [2 * q];
    for (let k = 0; k < queue.length; k++) {
      const vertex = queue[k];
      for (const [i, sign, high, low] of outgoing[vertex >> 1]) {
        if (!matches(x, high, low)) continue;
        const target = 2 * i + ((vertex & 1) ^ sign);
        if (!(reached & (1 << target))) {
          reached |= 1 << target;
          queue.push(target);
        }
      }
    }
    for (const vertex of queue) {
      if (vertex >= 2 * q) continue;
      const toggle = 1 << (vertex >> 1);
      const off = (x & (inputs - 1)) & ~toggle;
      const on = off | toggle;
      const [a, b] = vertex & 1 ? [on, off] : [off, on];
      seen.add(a * inputs + b);
    }
  }
  return [...seen].map((edge) => [Math.floor(edge / inputs), edge % inputs]);
}

function arbitraryUpdatePossible(edges, ones, zeros) {
  const graph = Array.from({ length: inputs }, () => []);
  for (const [a, b] of edges) graph[a].push(b);
  const queue = [...ones];
  const closure = new Set(ones);
  for (let k = 0; k < queue.length; k++) {
    for (const b of graph[queue[k]]) if (!closure.has(b)) {
      closure.add(b);
      queue.push(b);
    }
  }
  return !zeros.some((x) => closure.has(x));
}

function satisfiable(clauses, allowed) {
  function visit(known, yes) {
    while (true) {
      let unit = 0;
      let sign = 0;
      let branch = 0;
      let smallest = Infinity;
      for (const [positive, negative] of clauses) {
        if ((positive & yes) || (negative & known & ~yes)) continue;
        const unknown = (positive | negative) & ~known;
        if (!unknown) return false;
        if (!(unknown & (unknown - 1))) {
          unit = unknown;
          sign = unit & positive;
          break;
        }
        let count = 0;
        for (let bits = unknown; bits; bits &= bits - 1) count++;
        if (count < smallest) {
          branch = unknown & -unknown;
          smallest = count;
        }
      }
      if (!unit) return !branch || visit(known | branch, yes) || visit(known | branch, yes | branch);
      known |= unit;
      yes |= sign;
    }
  }
  return visit(allLiterals ^ allowed, 0);
}

function classify(models, fullCheck) {
  const counts = { architectures: models.length, fixedPointImpossible: 0, localImpossible: 0,
    conjunctionPossible: 0, arbitraryBooleanPossible: 0 };
  for (const model of models) {
    const masks = rowMasks(model.rows);
    const states = fixedPointBits(model, masks, fullCheck);
    const ones = states.filter((x) => x < inputs);
    const zeros = states.filter((x) => x >= inputs).map((x) => x - inputs);
    let allowed = allLiterals;
    for (const x of ones) for (let j = 0; j < q; j++) allowed &= ~literalBit(j, 1 - valueAt(x, j));
    function mismatches(x, omit = -1) {
      let result = 0;
      for (let j = 0; j < q; j++) if (j !== omit) result |= literalBit(j, 1 - valueAt(x, j));
      return result & allowed;
    }
    const clauses = Array.from({ length: q }, (_, j) => [0, 3 << (2 * j)]);
    for (const x of zeros) clauses.push([mismatches(x), 0]);
    const fixedPossible = satisfiable(clauses, allowed);
    const edges = updateImplications(guardedArcs(model.rows, masks));
    const arbitrary = arbitraryUpdatePossible(edges, ones, zeros);
    if (arbitrary) counts.arbitraryBooleanPossible++;
    if (!fixedPossible) {
      counts.fixedPointImpossible++;
    } else if (!arbitrary) {
      counts.localImpossible++;
    } else {
      for (const [a, b] of edges) {
        const j = Math.log2(a ^ b);
        assert(Number.isInteger(j));
        const trigger = literalBit(j, valueAt(a, j));
        if (allowed & trigger) clauses.push([mismatches(a, j), trigger]);
      }
      if (satisfiable(clauses, allowed)) counts.conjunctionPossible++;
      else counts.localImpossible++;
    }
  }
  return counts;
}

function verifyRelaxedExample() {
  // Coordinates are x0, x1, x2, x3, b0, a1, a2, b2, a3, b3, q.
  const rows = [[[2, 0], [7, 0], [8, 0]], [[3, 0], [9, 0], [10, 1]],
    [[0, 0], [4, 0], [5, 0]], [[1, 0], [6, 0], [10, 0]], [[0, 1]], [[1, 1], [10, 1]],
    [[2, 1], [7, 1]], [[2, 1]], [[3, 1], [9, 1]], [[3, 1]]];
  const images = Array.from({ length: 2 * inputs }, (_, x) => {
    let result = 0;
    for (const [i, row] of rows.entries()) {
      if (row.every(([j, b]) => valueAt(x, j) === b)) result |= 1 << i;
    }
    if (!valueAt(x, 3) && !valueAt(x, 9) && (!valueAt(x, 0) || !valueAt(x, 4))) result |= 1 << q;
    return result;
  });
  let fixedPoints = 0;
  let negativeCycleStates = 0;
  for (let x = 0; x < images.length; x++) {
    const image = images[x];
    if (x === image) fixedPoints++;
    const arcs = Array.from({ length: q + 1 }, (_, j) => {
      const delta = image ^ images[x ^ (1 << j)];
      const edges = [];
      for (let i = 0; i <= q; i++) {
        if (delta & (1 << i)) edges.push([i, valueAt(x, j) ^ valueAt(image, i)]);
      }
      return edges;
    });
    let negative = false;
    for (let j = 0; j <= q && !negative; j++) {
      const queue = [2 * j];
      const seen = new Set(queue);
      for (let k = 0; k < queue.length && !negative; k++) {
        for (const [i, sign] of arcs[queue[k] >> 1]) {
          const target = 2 * i + ((queue[k] & 1) ^ sign);
          if (target === 2 * j + 1) {
            negative = true;
            break;
          }
          if (!seen.has(target)) {
            seen.add(target);
            queue.push(target);
          }
        }
      }
    }
    if (negative) negativeCycleStates++;
  }
  return { states: images.length, fixedPoints, negativeCycleStates };
}

const { counts, models } = architectures();
const baseline = classify(models, true);
const additional = classify(extraGuards(models), false);
const relaxed = verifyRelaxedExample();
assert.deepEqual(counts, { sharingAssignments: 7776, contradictory: 192, duplicates: 6800,
  distinct: 784, existingNegative: 472, survivors: 312 });
assert.deepEqual(baseline, { architectures: 312, fixedPointImpossible: 24, localImpossible: 288,
  conjunctionPossible: 0, arbitraryBooleanPossible: 12 });
assert.equal(additional.architectures, 1396);
assert.equal(additional.fixedPointImpossible, 66);
assert.equal(additional.localImpossible, 1330);
assert.equal(additional.conjunctionPossible, 0);
assert.deepEqual(relaxed, { states: 2048, fixedPoints: 0, negativeCycleStates: 0 });
console.log(JSON.stringify({ counts, baseline, additional, relaxed }, null, 2));
