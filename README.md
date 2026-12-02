[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Rapisterr/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Rapisterr/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# nonogram-solver-01-run-20261202

A nonogram solver for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program answers a whole set of 10 drawn nonogram puzzles in a single run, within the 60-second wall budget, deterministically (two runs write identical bytes).

## Method

Written from the puzzle spec alone — no external solver code.

- **Line solving by dynamic programming.** For each row and column, forward and backward placement tables over its clue blocks decide, for every cell, whether a filled or an empty value still occurs in some placement that agrees with the cells fixed so far. Cells with only one option are forced. The same DP counts placements (capped) and per-cell fill marginals.
- **Propagation queue.** Line solving repeats only for lines a change touched, until no line changes.
- **Probing.** For every unknown cell, both values are tried with propagation (each probe's work capped, so one deep cascade cannot eat the budget). If one value contradicts, the other is forced. Repeated to a fixpoint — cheap shallow probes first, deeper probes only once the shallow ones stall. This is what cracks the medium puzzles: plain line solving leaves ~99% of cells unknown on these random grids, but probing fixes a steady stream and each fix feeds more propagation.
- **Backtracking search.** When probing stalls, the solver branches on the unknown cell of the most constrained line whose fill marginal is most extreme, trying its majority value first.
- **Work budgets, never the clock.** Budgets are counted in line solves and search nodes (one budget shared by the whole set, with per-tier caps: the 40–50 puzzles get the largest share, since they are the ones this solver sometimes cracks). No wall-clock reads anywhere, so two executions write identical bytes.
- **Every instance always gets a well-formed answer**, even if its budget runs out (unknown cells written as `.`).

## Results (kit practice set, verified with the kit's own checker)

- **Practice score: 600,000** — 6 of 10 puzzles solved (i001–i006), 10 of 10 answered in valid format, ~20 s wall.
- Three freshly drawn sets with the kit generator (different seeds, same tiers): 500,000 / 600,000 / 500,000 — so the expected scored-set score is roughly 500,000–600,000.
- Two runs on the practice set write byte-identical outputs.

Why not 10/10: the puzzles have essentially unique solutions (the small practice puzzles have 2–6 solutions each), and the 60–70 puzzles leave ~99% of cells unknown after line solving — single-cell probing fixes almost nothing there, and cell-by-cell backtracking wanders without meeting a contradiction for thousands of decisions. Belief propagation and local search were tried on them and did not beat this approach.

## Files

- `main.ts` — the solver (Node 22, standard library only). Reads `MAKEFUN_INPUT_DIR` (default `/input`), writes `solution.txt` per instance under `MAKEFUN_OUTPUT_DIR` (default `/output`). Local run: `MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts`.
- `prompt.txt` — the bounty instruction this entry was built from.
