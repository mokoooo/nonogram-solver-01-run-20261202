import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FILLED = 1;
const EMPTY = 2;
const CONTRADICTION = 0;
const STABLE = 1;
const LIMIT = -1;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clues = lines.slice(1).map(line => line.trim() === '0' ? [] : line.trim().split(/\s+/).map(Number));
  return { width, height, clues };
}

function solve({ width, height, clues }) {
  const area = width * height;
  const lineCount = width + height;
  const grid = new Uint8Array(area);
  let best = grid.slice();
  let bestSize = 0;
  let work = 0;
  const budget = 100_000 * area;

  const lines = clues.map((blocks, id) => {
    const row = id < height;
    const length = row ? width : height;
    const base = [0];
    let filled = 0;
    for (let j = 0; j < blocks.length; j++) {
      filled += blocks[j];
      base.push(base[j] + blocks[j] + (j + 1 < blocks.length ? 1 : 0));
    }
    const stride = length - base.at(-1) + 1;
    return {
      blocks, base, stride, length, filled, states: stride * base.length,
      start: row ? id * width : id - height, step: row ? 1 : width,
    };
  });
  const rowOf = new Uint8Array(area);
  const colOf = new Uint8Array(area);
  for (let i = 0; i < area; i++) {
    rowOf[i] = (i / width) | 0;
    colOf[i] = height + i % width;
  }

  const unknown = Int32Array.from(lines, line => line.length);
  const needed = Int32Array.from(lines, line => line.filled);
  const pressure = new Float64Array(lineCount);
  const trail = [];
  // Each bit names a branch assumption sufficient, with the others, for a deduction.
  const reasons = Array(area).fill(0n);
  let conflict = 0n;

  function lineSupport(id) {
    const { length, start, step } = lines[id];
    work += length;
    let support = 0n;
    for (let p = 0, cell = start; p < length; p++, cell += step) {
      if (grid[cell] !== 0) support |= reasons[cell];
    }
    return support;
  }

  function rejectLine(id) {
    conflict = lineSupport(id);
    return false;
  }
  const pressureTrail = [];
  const queue = new Int32Array(lineCount);
  const queued = new Uint8Array(lineCount);
  let head = 0;
  let tail = 0;

  function enqueue(id) {
    if (queued[id]) return;
    queued[id] = 1;
    queue[tail++ % lineCount] = id;
  }

  function resetQueue() {
    queued.fill(0);
    head = 0;
    tail = 0;
  }

  function assign(cell, value, reason, source = -1) {
    const row = rowOf[cell];
    const col = colOf[cell];
    grid[cell] = value;
    reasons[cell] = reason;
    trail.push(cell);
    unknown[row]--;
    unknown[col]--;
    if (value === FILLED) {
      needed[row]--;
      needed[col]--;
    }
    if (row !== source) enqueue(row);
    if (col !== source) enqueue(col);
  }

  function undo(mark, pressureMark) {
    while (trail.length > mark) {
      const cell = trail.pop();
      const row = rowOf[cell];
      const col = colOf[cell];
      unknown[row]++;
      unknown[col]++;
      if (grid[cell] === FILLED) {
        needed[row]++;
        needed[col]++;
      }
      grid[cell] = 0;
    }
    while (pressureTrail.length > pressureMark) {
      const previous = pressureTrail.pop();
      pressure[pressureTrail.pop()] = previous;
    }
    resetQueue();
  }

  const maxStates = Math.max(...lines.map(line => line.states));
  const maxLength = Math.max(width, height);
  const prefix = new Float64Array(maxStates);
  const suffix = new Float64Array(maxStates);
  const blockWeight = new Float64Array(maxStates);
  const coverage = new Float64Array(maxLength + 1);
  const cells = new Uint8Array(maxLength + 1);
  const fillRun = new Uint8Array(maxLength + 1);
  const products = new Float64Array(maxLength + 1);

  function updatePressure(id, placements) {
    const score = Math.log2(placements);
    if (pressure[id] !== score) {
      pressureTrail.push(id, pressure[id]);
      pressure[id] = score;
    }
  }

  function solveLine(id) {
    const line = lines[id];
    const { blocks, length, states, start, step } = line;
    const fill = needed[id];
    if (fill < 0 || fill > unknown[id]) return rejectLine(id);
    if (fill === 0 || fill === unknown[id]) {
      // The total fixes all remaining cells. Check the runs before committing them.
      work += length;
      const value = fill === 0 ? EMPTY : FILLED;
      let run = 0;
      let j = 0;
      for (let p = 0, cell = start; p < length; p++, cell += step) {
        if ((grid[cell] || value) === FILLED) run++;
        else if (run > 0) {
          if (run !== blocks[j++]) return rejectLine(id);
          run = 0;
        }
      }
      if (run > 0 && run !== blocks[j++]) return rejectLine(id);
      if (j !== blocks.length) return rejectLine(id);
      if (unknown[id] > 0) {
        const reason = lineSupport(id);
        for (let p = 0, cell = start; p < length; p++, cell += step) {
          if (grid[cell] === 0) assign(cell, value, reason, id);
        }
      }
      updatePressure(id, 1);
      return true;
    }

    work += 2 * states + length;
    const placements = summarizeLine(line);
    if (placements === 0) return rejectLine(id);
    updatePressure(id, placements);
    let covered = 0;
    let reason;
    for (let p = 0, cell = start; p < length; p++, cell += step) {
      covered += coverage[p];
      if (cells[p] === 0 && (covered === placements || covered === 0)) {
        reason ??= lineSupport(id);
        assign(cell, covered === 0 ? EMPTY : FILLED, reason, id);
      }
    }
    return true;
  }

  function summarizeLine({ blocks, base, stride, length, states, start, step }, incoming) {
    if (incoming === undefined) {
      for (let p = 0, cell = start; p < length; p++, cell += step) cells[p] = grid[cell];
    } else {
      products[0] = 1;
      for (let p = 0, cell = start; p < length; p++, cell += step) {
        cells[p] = grid[cell];
        products[p + 1] = products[p] * (cells[p] === 0 ? Math.exp(incoming[cell]) : 1);
      }
    }
    cells[length] = FILLED;
    fillRun[length] = 0;
    for (let p = length - 1; p >= 0; p--) fillRun[p] = cells[p] === EMPTY ? 0 : fillRun[p + 1] + 1;

    // A state records the blocks already placed and the extra blanks already used.
    // A block transition consumes its mandatory separator, except for the last block.
    prefix.fill(0, 0, states);
    prefix[0] = 1;
    for (let j = 0, offset = 0; j <= blocks.length; j++, offset += stride) {
      const block = blocks[j] ?? 0;
      const lastBlock = j === blocks.length - 1;
      for (let s = 0, p = base[j]; s < stride; s++, p++) {
        const from = offset + s;
        const count = prefix[from];
        if (count === 0) continue;
        if (s + 1 < stride && cells[p] !== FILLED) prefix[from + 1] += count;
        if (block !== 0 && fillRun[p] >= block && (lastBlock || cells[p + block] !== FILLED)) {
          const weight = incoming === undefined ? 1 : products[p + block] / products[p];
          blockWeight[from] = weight;
          prefix[from + stride] += count * weight;
        } else {
          blockWeight[from] = 0;
        }
      }
    }
    const placements = prefix[states - 1];
    if (placements === 0) return 0;

    // Each feasible block edge covers its interval in prefix count × suffix count paths.
    // A difference array sums these counts for every position in one pass.
    coverage.fill(0, 0, length + 1);
    for (let j = blocks.length, offset = states - stride; j >= 0; j--, offset -= stride) {
      const block = blocks[j];
      for (let s = stride - 1, p = base[j] + s; s >= 0; s--, p--) {
        const from = offset + s;
        if (prefix[from] === 0) {
          suffix[from] = 0;
          continue;
        }
        let count = from === states - 1 ? 1 : 0;
        if (s + 1 < stride && cells[p] !== FILLED) count += suffix[from + 1];
        const weight = blockWeight[from];
        if (weight !== 0) {
          const withBlock = suffix[from + stride] * weight;
          const paths = prefix[from] * withBlock;
          coverage[p] += paths;
          coverage[p + block] -= paths;
          count += withBlock;
        }
        suffix[from] = count;
      }
    }
    return placements;
  }

  function propagate() {
    while (head < tail) {
      if (work >= budget) return LIMIT;
      const id = queue[head++ % lineCount];
      queued[id] = 0;
      if (!solveLine(id)) return CONTRADICTION;
    }
    if (trail.length > bestSize) {
      bestSize = trail.length;
      best = grid.slice();
    }
    return STABLE;
  }

  const probeCount = 8;
  const candidates = new Int32Array(probeCount);
  const ranks = new Float64Array(probeCount);
  const firstTrial = new Uint8Array(area);
  const trialSeen = new Uint32Array(area);
  let trialId = 0;
  const common = new Int32Array(area);
  const firstReasons = Array(area);
  const commonReasons = Array(area);

  const rowBelief = new Float64Array(area);
  const colBelief = new Float64Array(area);
  // Pass conditional log odds across the grid to rank guesses. Only exact propagation
  // and contradictions can force a cell, regardless of its estimated probability.
  function passMessages() {
    for (let id = 0; id < lineCount && work < budget; id++) {
      if (unknown[id] === 0) continue;
      const line = lines[id];
      const { length, states, start, step } = line;
      const incoming = id < height ? colBelief : rowBelief;
      const outgoing = id < height ? rowBelief : colBelief;
      work += 3 * states + 5 * length;
      const total = summarizeLine(line, incoming);
      let filled = 0;
      for (let p = 0, cell = start; p < length; p++, cell += step) {
        filled += coverage[p];
        if (cells[p] === 0) {
          const fraction = Math.max(1e-12, Math.min(1 - 1e-12, filled / total));
          const logOdds = Math.log(fraction / (1 - fraction)) - incoming[cell];
          outgoing[cell] = 0.35 * outgoing[cell] + 0.65 * Math.max(-7, Math.min(7, logOdds));
        }
      }
    }
  }

  function rankCandidates() {
    work += area;
    let count = 0;
    for (let cell = 0; cell < area; cell++) {
      if (grid[cell] !== 0) continue;
      const ambiguity = pressure[rowOf[cell]] + pressure[colOf[cell]];
      const rank = 0.03 * ambiguity - Math.abs(rowBelief[cell] + colBelief[cell]);
      let k = Math.min(count, probeCount - 1);
      if (count === probeCount && rank >= ranks[k]) continue;
      while (k > 0 && rank < ranks[k - 1]) {
        ranks[k] = ranks[k - 1];
        candidates[k] = candidates[k - 1];
        k--;
      }
      ranks[k] = rank;
      candidates[k] = cell;
      count = Math.min(count + 1, probeCount);
    }
    return count;
  }

  const stack = [];
  for (let id = 0; id < lineCount; id++) enqueue(id);
  let status = propagate();
  let passes = 16;
  search: while (status !== LIMIT && bestSize < area) {
    if (status === CONTRADICTION) {
      // Changes after the newest assumption in the conflict cannot repair it.
      while (stack.length > 0 && (conflict & stack.at(-1).bit) === 0n) {
        stack.pop();
      }
      if (stack.length === 0) break;
      rowBelief.fill(0);
      colBelief.fill(0);
      passes = 12;
      const { cell, value, bit, mark, pressureMark } = stack.pop();
      undo(mark, pressureMark);
      assign(cell, value, conflict & ~bit);
      status = propagate();
      continue;
    }

    for (let iter = 0; iter < passes && work < budget; iter++) passMessages();
    passes = 3;
    if (work >= budget) break;
    const count = rankCandidates();
    const mark = trail.length;
    const pressureMark = pressureTrail.length;
    const bit = 1n << BigInt(stack.length);
    const withoutProbe = ~bit;
    let branchCell = -1;
    let branchValue = FILLED;
    let branchImpact = -1;
    for (let k = 0; k < count; k++) {
      const cell = candidates[k];
      const belief = rowBelief[cell] + colBelief[cell];
      const first = belief >= 0 ? FILLED : EMPTY;
      const second = 3 - first;
      trialId++;

      assign(cell, first, bit);
      const a = propagate();
      if (a === LIMIT || bestSize === area) break search;
      const aSize = trail.length - mark;
      const aConflict = conflict;
      if (a === STABLE) {
        for (let i = 0; i < aSize; i++) {
          const changed = trail[mark + i];
          trialSeen[changed] = trialId;
          firstTrial[changed] = grid[changed];
          firstReasons[changed] = reasons[changed];
        }
      }
      undo(mark, pressureMark);

      assign(cell, second, bit);
      const b = propagate();
      if (b === LIMIT || bestSize === area) break search;
      if (a === CONTRADICTION) {
        if (b === CONTRADICTION) {
          conflict = (conflict | aConflict) & withoutProbe;
        } else {
          // Replace the surviving assumption with the reasons its opposite failed.
          for (let i = mark; i < trail.length; i++) {
            const changed = trail[i];
            if (reasons[changed] & bit) reasons[changed] = (reasons[changed] | aConflict) & withoutProbe;
          }
        }
        status = b;
        continue search;
      }

      const bSize = trail.length - mark;
      let commonCount = 0;
      if (b === STABLE) {
        for (let i = mark; i < trail.length; i++) {
          const changed = trail[i];
          if (trialSeen[changed] === trialId && firstTrial[changed] === grid[changed]) {
            commonReasons[commonCount] = (firstReasons[changed] | reasons[changed]) & withoutProbe;
            common[commonCount++] = (changed << 2) | grid[changed];
          }
        }
      }
      undo(mark, pressureMark);

      if (b === CONTRADICTION) {
        assign(cell, first, conflict & withoutProbe);
        status = propagate();
        continue search;
      }
      if (commonCount > 0) {
        for (let i = 0; i < commonCount; i++) {
          const assignment = common[i];
          assign(assignment >> 2, assignment & 3, commonReasons[i]);
        }
        status = propagate();
        continue search;
      }

      const impact = Math.abs(belief) + 0.03 * Math.log2(aSize * bSize);
      if (impact > branchImpact) {
        branchImpact = impact;
        branchCell = cell;
        branchValue = first;
      }
    }

    stack.push({ cell: branchCell, value: 3 - branchValue, bit, mark, pressureMark });
    assign(branchCell, branchValue, bit);
    status = propagate();
  }
  return best;
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (let i = 1; i <= 10; i++) {
  const id = `i${String(i).padStart(3, '0')}`;
  const puzzle = readPuzzle(readFileSync(join(input, id, 'puzzle.txt'), 'utf8'));
  const grid = solve(puzzle);
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  const dir = join(output, id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'solution.txt'), rows.join('\n') + '\n');
}
