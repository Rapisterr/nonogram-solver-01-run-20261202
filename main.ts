// Nonogram solver: one program answers a whole set of 10 puzzles in one run.
// Usage (local): MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
// Grader: node /bot/main.ts with /input and /output.
//
// Method (written from the puzzle spec, no external solver code):
//  - Line solving by dynamic programming: for each row/column, forward and
//    backward placement tables over its clue blocks decide, for every cell,
//    whether a filled or an empty value still occurs in some placement that
//    agrees with the cells fixed so far. Cells with only one option are forced.
//    The same DP also counts placements (capped) and per-cell fill marginals.
//  - A propagation queue repeats line solving only for lines a change touched,
//    until no line changes.
//  - Probing: for every unknown cell, try both values with propagation (each
//    probe's work capped, so one deep cascade cannot eat the budget). If one
//    value contradicts, the other is forced. Repeated to a fixpoint. This is
//    what cracks the medium puzzles: plain line solving leaves ~99% of cells
//    unknown, but probing fixes a steady stream and each fix feeds more
//    propagation.
//  - When probing stalls, backtracking search branches on the unknown cell
//    of the most constrained line whose fill marginal is most extreme, trying
//    its majority value first.
//  - Budgets are counted in units of work (line solves / search nodes), never
//    in wall-clock time, so two executions write identical bytes. One budget
//    is shared by the whole set: small puzzles spend little, the big ones
//    share the rest.
//  - Every instance always gets a well-formed answer file, even if its
//    search budget runs out (unknown cells written as '.').

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets (deterministic: counted, not timed).
const COUNT_CAP = 1000000; // placement counts above this are all "many"
const PROBE_SOLVE_CAP = 150;
const MAX_LINE_SOLVES_PER_PUZZLE = 400000;
// No single puzzle may hog the set budget: each gets at most this many
// line solves, so the later big puzzles still get a real attempt.
const MAX_SOLVES_PER_PUZZLE = 250000;
// Work caps by tier (the generator's fixed tier order: i001-i002 small,
// i003-i004 small-medium, i005-i006 40-50, i007-i010 60-70). The 40-50
// puzzles are the ones this solver sometimes cracks, so they get the
// largest share; the 60-70 puzzles have never been cracked by any method
// tried here, so they get a smaller share rather than starving the rest.
const SOLVES_CAP_BY_TIER = [10000, 10000, 10000, 10000, 400000, 400000, 100000, 100000, 100000, 100000];
const MAX_NODES_PER_PUZZLE = 500000;

// Scratch buffers for line solving, reused across calls (max line 70,
// max blocks ~35). Flat arrays indexed [i * (k + 1) + j].
const MAXN = 72;
const MAXK = 40;
const STRIDE = MAXK + 1;
const prefB = new Uint8Array((MAXN + 1) * STRIDE);
const prefC = new Float64Array((MAXN + 1) * STRIDE);
const suffB = new Uint8Array((MAXN + 1) * STRIDE);
const preEmpty = new Int32Array(MAXN + 1);
const preFilled = new Int32Array(MAXN + 1);
const fillDiff = new Int32Array(MAXN + 2);
const fillMark = new Uint8Array(MAXN);
const suffC = new Float64Array((MAXN + 1) * STRIDE);
const fillCount = new Float64Array(MAXN);

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Solve one line in place. `known` is an Int8Array of length n with
// -1 unknown, 0 empty, 1 filled; `blocks` is the clue.
// Returns { ok, changed, count } where count is the number of placements
// consistent with `known` (capped at COUNT_CAP), or ok=false on contradiction.
function solveLine(known, blocks) {
  const n = known.length;
  const k = blocks.length;
  const W = k + 1;
  for (let i = 0; i < n; i++) {
    preEmpty[i + 1] = preEmpty[i] + (known[i] === 0 ? 1 : 0);
    preFilled[i + 1] = preFilled[i] + (known[i] === 1 ? 1 : 0);
  }
  const rangeHasEmpty = (a, b) => preEmpty[b] - preEmpty[a] > 0;

  prefB.fill(0, 0, (n + 1) * W);
  prefC.fill(0, 0, (n + 1) * W);
  prefB[0] = 1;
  prefC[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    const cellEmptyOk = known[i - 1] !== 1;
    for (let j = 0; j <= k; j++) {
      if (cellEmptyOk && prefB[prev + j]) {
        prefB[row + j] = 1;
        const v = prefC[row + j] + prefC[prev + j];
        prefC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
    for (let j = 1; j <= k; j++) {
      const L = blocks[j - 1];
      const s = i - L;
      if (s < 0) continue;
      if (rangeHasEmpty(s, i)) continue;
      if (j === 1) {
        if (prefB[s * W]) {
          prefB[row + j] = 1;
          const v = prefC[row + j] + prefC[s * W];
          prefC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
        }
      } else if (s > 0 && known[s - 1] !== 1 && prefB[(s - 1) * W + j - 1]) {
        prefB[row + j] = 1;
        const v = prefC[row + j] + prefC[(s - 1) * W + j - 1];
        prefC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
  }
  if (!prefB[n * W + k]) return { ok: false, changed: false, count: 0 };

  suffB.fill(0, 0, (n + 1) * W);
  suffC.fill(0, 0, (n + 1) * W);
  suffB[n * W + k] = 1;
  suffC[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * W;
    const next = (i + 1) * W;
    const cellEmptyOk = known[i] !== 1;
    for (let j = 0; j <= k; j++) {
      if (cellEmptyOk && suffB[next + j]) {
        suffB[row + j] = 1;
        const v = suffC[row + j] + suffC[next + j];
        suffC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
    for (let j = 0; j < k; j++) {
      const L = blocks[j];
      const e = i + L;
      if (e > n) continue;
      if (rangeHasEmpty(i, e)) continue;
      if (j === k - 1) {
        if (suffB[e * W + k]) {
          suffB[row + j] = 1;
          const v = suffC[row + j] + suffC[e * W + k];
          suffC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
        }
      } else if (e < n && known[e] !== 1 && suffB[(e + 1) * W + j + 1]) {
        suffB[row + j] = 1;
        const v = suffC[row + j] + suffC[(e + 1) * W + j + 1];
        suffC[row + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
  }

  // Cells that can be filled: mark every feasible block placement's range.
  fillDiff.fill(0, 0, n + 2);
  for (let j = 0; j < k; j++) {
    const L = blocks[j];
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (rangeHasEmpty(s, e)) continue;
      let before;
      if (j === 0) before = prefB[s * W] === 1;
      else before = s > 0 && known[s - 1] !== 1 && prefB[(s - 1) * W + j] === 1;
      if (!before) continue;
      let after;
      if (j === k - 1) after = suffB[e * W + k] === 1;
      else after = e < n && known[e] !== 1 && suffB[(e + 1) * W + j + 1] === 1;
      if (!after) continue;
      fillDiff[s]++;
      fillDiff[e]--;
    }
  }
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += fillDiff[i];
    fillMark[i] = acc > 0 ? 1 : 0;
  }

  let changed = false;
  for (let i = 0; i < n; i++) {
    if (known[i] !== -1) continue;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (prefB[i * W + j] && suffB[(i + 1) * W + j]) { canEmpty = true; break; }
    }
    const canFill = fillMark[i] === 1;
    if (!canEmpty && !canFill) return { ok: false, changed, count: 0 };
    if (!canEmpty) { known[i] = 1; changed = true; }
    else if (!canFill) { known[i] = 0; changed = true; }
  }
  return { ok: true, changed, count: prefC[n * W + k] };
}

// Per-cell marginals for one line: fillCount[i] = placements (capped)
// consistent with `known` that have cell i filled; returns the total count.
// Uses solveLine's DP tables, so call solveLine(known, blocks) first.
function lineMarginals(known, blocks) {
  const n = known.length;
  const k = blocks.length;
  const W = k + 1;
  fillCount.fill(0, 0, n);
  const total = prefC[n * W + k];
  for (let j = 0; j < k; j++) {
    const L = blocks[j];
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (preEmpty[e] - preEmpty[s] > 0) continue;
      let before;
      if (j === 0) before = prefC[s * W];
      else before = s > 0 && known[s - 1] !== 1 ? prefC[(s - 1) * W + j] : 0;
      if (!before) continue;
      let after;
      if (j === k - 1) after = suffC[e * W + k];
      else after = e < n && known[e] !== 1 ? suffC[(e + 1) * W + j + 1] : 0;
      if (!after) continue;
      const w = Math.min(COUNT_CAP, before * after);
      for (let i = s; i < e; i++) {
        const v = fillCount[i] + w;
        fillCount[i] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
  }
  return total;
}

// Grid: Int8Array width*height, row-major, -1 unknown, 0 empty, 1 filled.
// Propagates from the dirty lines only; records each line's placement count
// (valid for the final grid once the queue drains) into rowCount/colCount.
function propagate(grid, puzzle, budget, rowDirty, colDirty, rowCount, colCount) {
  const { width, height, rows, cols } = puzzle;
  const rowLine = new Int8Array(width);
  const colLine = new Int8Array(height);
  for (;;) {
    let anyDirty = false;
    for (let y = 0; y < height; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      anyDirty = true;
      for (let x = 0; x < width; x++) rowLine[x] = grid[y * width + x];
      if (++budget.solves > budget.limit) return { ok: true, exhausted: true };
      const r = solveLine(rowLine, rows[y]);
      if (!r.ok) return { ok: false, exhausted: false };
      rowCount[y] = r.count;
      for (let x = 0; x < width; x++) {
        if (rowLine[x] !== grid[y * width + x]) {
          grid[y * width + x] = rowLine[x];
          colDirty[x] = 1;
        }
      }
    }
    for (let x = 0; x < width; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      anyDirty = true;
      for (let y = 0; y < height; y++) colLine[y] = grid[y * width + x];
      if (++budget.solves > budget.limit) return { ok: true, exhausted: true };
      const r = solveLine(colLine, cols[x]);
      if (!r.ok) return { ok: false, exhausted: false };
      colCount[x] = r.count;
      for (let y = 0; y < height; y++) {
        if (colLine[y] !== grid[y * width + x]) {
          grid[y * width + x] = colLine[y];
          rowDirty[y] = 1;
        }
      }
    }
    if (!anyDirty) break;
  }
  return { ok: true, exhausted: false };
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

// Branching line: the row or column with the fewest remaining placements
// (>1), using counts from the propagation pass.
function pickLine(grid, puzzle, rowCount, colCount) {
  const { width, height } = puzzle;
  let bestCount = Infinity;
  let best = null;
  for (let y = 0; y < height; y++) {
    if (rowCount[y] <= 1 || rowCount[y] >= bestCount) continue;
    for (let x = 0; x < width; x++) {
      if (grid[y * width + x] === -1) { bestCount = rowCount[y]; best = { isRow: true, index: y }; break; }
    }
    if (bestCount <= 2) return best;
  }
  for (let x = 0; x < width; x++) {
    if (colCount[x] <= 1 || colCount[x] >= bestCount) continue;
    for (let y = 0; y < height; y++) {
      if (grid[y * width + x] === -1) { bestCount = colCount[x]; best = { isRow: false, index: x }; break; }
    }
    if (bestCount <= 2) return best;
  }
  if (best === null) {
    // Counts can go stale after a failed branch (they were recorded for a
    // grid with one extra cell fixed); never give up while cells are open.
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === -1) {
        const y = (i / width) | 0;
        return { isRow: true, index: y, stale: true };
      }
    }
  }
  return best;
}

// Enumerate every placement of a line consistent with its known cells,
// up to cap+1 (the +1 tells the caller the line has too many placements).
// A placement is an Int8Array of 0/1 of the line length.
function enumeratePlacements(known, blocks, cap) {
  const n = known.length;
  const k = blocks.length;
  const out = [];
  const cells = new Int8Array(n).fill(0);
  // Minimum length the blocks from j on need (blocks + mandatory gaps).
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + blocks[j] + (j + 1 < k ? 1 : 0);
  function rec(j, pos) {
    if (out.length > cap) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (known[i] === 1) return;
      out.push(Int8Array.from(cells));
      return;
    }
    const L = blocks[j];
    for (let s = pos; s + minLen[j] <= n; s++) {
      // Cells [pos, s) must be empty.
      let ok = true;
      for (let i = pos; i < s; i++) if (known[i] === 1) { ok = false; break; }
      if (!ok) break; // a forced-filled cell blocks every later start too
      for (let i = s; i < s + L; i++) if (known[i] === 0) { ok = false; break; }
      if (!ok) continue;
      if (j + 1 < k && known[s + L] === 1) continue;
      for (let i = s; i < s + L; i++) cells[i] = 1;
      rec(j + 1, j + 1 === k ? s + L : s + L + 1);
      for (let i = s; i < s + L; i++) cells[i] = 0;
      if (out.length > cap) return;
    }
  }
  rec(0, 0);
  return out;
}

const PLACEMENT_CAP = 128;

// Probing: for every unknown cell, try both values with propagation. If
// one value contradicts, the other is forced. Repeat passes until a pass
// fixes nothing. Returns true when the grid is consistent (possibly
// solved), false on contradiction, 'exhausted' when the work budget runs
// out. This is what cracks random puzzles: plain line solving leaves
// ~99% of cells unknown, but probing fixes a steady stream of cells and
// each fix feeds more propagation, so passes converge to a nearly solved
// grid that backtracking finishes at once.
function probeFixpoint(grid, puzzle, budget, rowCount, colCount) {
  const { width, height } = puzzle;
  const scratchRow = new Float64Array(height).fill(Infinity);
  const scratchCol = new Float64Array(width).fill(Infinity);
  for (let pass = 0; pass < 16; pass++) {
    // Cheap shallow probes first (they fix most cells on some puzzles for
    // a fraction of the cost); deeper probes only from pass 4 on, when the
    // shallow ones stall.
    const probeCap = pass < 3 ? 40 : PROBE_SOLVE_CAP;
    let fixed = 0;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== -1) continue;
      const x = i % width;
      const y = (i / width) | 0;
      let okFill = true;
      let okEmpty = true;
      for (const v of [1, 0]) {
        const g2 = Int8Array.from(grid);
        g2[i] = v;
        const rd = new Uint8Array(height);
        const cd = new Uint8Array(width);
        rd[y] = 1;
        cd[x] = 1;
        // A probe is only trusted when its propagation finishes: cap each
        // probe's work so one deep cascade cannot eat the whole budget.
        // An unfinished probe simply yields no fix (safe, just weaker).
        const pb = { solves: 0, nodes: 0, maxSolves: probeCap, maxNodes: 100000000, limit: probeCap };
        const r = propagate(g2, puzzle, pb, rd, cd, scratchRow, scratchCol);
        budget.solves += pb.solves;
        if (budget.solves > budget.limit) return 'exhausted';
        if (!r.ok) {
          if (v === 1) okFill = false;
          else okEmpty = false;
        }
      }
      if (!okFill && !okEmpty) return false;
      if (!okFill) { grid[i] = 0; fixed++; }
      else if (!okEmpty) { grid[i] = 1; fixed++; }
    }
    if (fixed === 0) return true;
    const rd = new Uint8Array(height).fill(1);
    const cd = new Uint8Array(width).fill(1);
    const r = propagate(grid, puzzle, budget, rd, cd, rowCount, colCount);
    if (!r.ok) return false;
    if (r.exhausted) return 'exhausted';
    if (isSolved(grid)) return true;
  }
  return true;
}

function search(grid, puzzle, budget, rowDirty, colDirty, rowCount, colCount, depth) {
  const p = propagate(grid, puzzle, budget, rowDirty, colDirty, rowCount, colCount);
  if (!p.ok) return null;
  if (p.exhausted) return 'exhausted';
  if (isSolved(grid)) return grid;
  if (depth === 0) {
    const pr = probeFixpoint(grid, puzzle, budget, rowCount, colCount);
    if (pr === false) return null;
    if (pr === 'exhausted') return 'exhausted';
    if (isSolved(grid)) return grid;
  }
  if (++budget.nodes > budget.maxNodes) return 'exhausted';
  const line = pickLine(grid, puzzle, rowCount, colCount);
  if (line === null) return 'exhausted';
  const { width, height } = puzzle;
  if (!line.stale) {
    // Marginal-guided cell branch: in the most constrained line, fix the
    // unknown cell whose fill marginal is most extreme, to its majority
    // value first. (Whole-line placement branching was tried and is worse:
    // min-count lines here still hold thousands of placements.)
    const known = line.isRow
      ? Int8Array.from(grid.subarray(line.index * width, (line.index + 1) * width))
      : (() => { const a = new Int8Array(height); for (let y = 0; y < height; y++) a[y] = grid[y * width + line.index]; return a; })();
    const blocks = line.isRow ? puzzle.rows[line.index] : puzzle.cols[line.index];
    const lr = solveLine(known, blocks);
    if (!lr.ok) return null;
    const total = lineMarginals(known, blocks);
    let bestIdx = -1, bestExt = -1, bestVal = 1;
    for (let i = 0; i < known.length; i++) {
      if (known[i] !== -1) continue;
      const m = total > 0 ? fillCount[i] / total : 0.5;
      const ext = Math.abs(m - 0.5);
      if (ext > bestExt) { bestExt = ext; bestIdx = i; bestVal = m >= 0.5 ? 1 : 0; }
    }
    if (bestIdx !== -1) {
      const idx = line.isRow ? line.index * width + bestIdx : bestIdx * width + line.index;
      const x = idx % width, y = (idx / width) | 0;
      for (const v of [bestVal, 1 - bestVal]) {
        const next = Int8Array.from(grid);
        next[idx] = v;
        const rd = new Uint8Array(height);
        const cd = new Uint8Array(width);
        rd[y] = 1; cd[x] = 1;
        const r = search(next, puzzle, budget, rd, cd, rowCount, colCount, depth + 1);
        if (r && r !== 'exhausted') return r;
        if (budget.solves > budget.limit || budget.nodes > budget.maxNodes) return 'exhausted';
      }
      return null;
    }
    const placements = enumeratePlacements(known, blocks, PLACEMENT_CAP);
    if (placements.length === 0) return null;
    if (placements.length <= PLACEMENT_CAP) {
      for (const pl of placements) {
        const next = Int8Array.from(grid);
        if (line.isRow) {
          for (let x = 0; x < width; x++) next[line.index * width + x] = pl[x];
        } else {
          for (let y = 0; y < height; y++) next[y * width + line.index] = pl[y];
        }
        const rd = new Uint8Array(height);
        const cd = new Uint8Array(width);
        if (line.isRow) { rd[line.index] = 1; cd.fill(1); }
        else { cd[line.index] = 1; rd.fill(1); }
        const r = search(next, puzzle, budget, rd, cd, rowCount, colCount, depth + 1);
        if (r && r !== 'exhausted') return r;
        if (budget.solves > budget.limit || budget.nodes > budget.maxNodes) return 'exhausted';
      }
      return null;
    }
  }
  // Too many placements (or stale counts): branch on one unknown cell.
  let idx = -1;
  if (line.isRow) {
    for (let x = 0; x < width; x++) {
      if (grid[line.index * width + x] === -1) { idx = line.index * width + x; break; }
    }
  } else {
    for (let y = 0; y < height; y++) {
      if (grid[y * width + line.index] === -1) { idx = y * width + line.index; break; }
    }
  }
  if (idx === -1) return 'exhausted';
  const x = idx % width;
  const y = (idx / width) | 0;
  for (const v of [1, 0]) {
    const next = Int8Array.from(grid);
    next[idx] = v;
    const rd = new Uint8Array(height);
    const cd = new Uint8Array(width);
    rd[y] = 1;
    cd[x] = 1;
    const r = search(next, puzzle, budget, rd, cd, rowCount, colCount, depth + 1);
    if (r && r !== 'exhausted') return r;
    if (budget.solves > budget.limit || budget.nodes > budget.maxNodes) return 'exhausted';
  }
  return null;
}

function solvePuzzle(puzzle, budget, solveCap) {
  budget.limit = Math.min(budget.maxSolves, budget.solves + solveCap);
  const grid = new Int8Array(puzzle.width * puzzle.height).fill(-1);
  const rowDirty = new Uint8Array(puzzle.height).fill(1);
  const colDirty = new Uint8Array(puzzle.width).fill(1);
  const rowCount = new Float64Array(puzzle.height).fill(Infinity);
  const colCount = new Float64Array(puzzle.width).fill(Infinity);
  const r = search(grid, puzzle, budget, rowDirty, colDirty, rowCount, colCount, 0);
  const solved = r !== null && r !== 'exhausted';
  return { grid: solved ? r : grid, solved, budget };
}

function gridToText(grid, width, height) {
  const lines = [];
  for (let y = 0; y < height; y++) {
    let s = '';
    for (let x = 0; x < width; x++) s += grid[y * width + x] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(INPUT_DIR).sort();
// One work budget for the whole set (counted, never timed): small puzzles
// spend little, the big ones share the rest. Deterministic across runs.
const globalBudget = { solves: 0, nodes: 0, maxSolves: 1100000, maxNodes: 1000000, limit: 1100000 };
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const { grid, solved, budget } = solvePuzzle(puzzle, globalBudget, SOLVES_CAP_BY_TIER[k] ?? MAX_SOLVES_PER_PUZZLE);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridToText(grid, puzzle.width, puzzle.height));
  // Progress goes to stderr only; stdout stays clean and deterministic.
  process.stderr.write(`${id} ${puzzle.width}x${puzzle.height} ${solved ? 'solved' : 'best-effort'} solves=${budget.solves} nodes=${budget.nodes}\n`);
}
