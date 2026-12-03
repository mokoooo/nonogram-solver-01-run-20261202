# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Solves ten nonograms in one run using exact line propagation, probing, and
deterministic backtracking. It writes a partial grid if the puzzle reaches its
size-based work limit.

Run with Node.js 22.18 or later. Point the input directory at the kit's
`practice/input` to try the practice set.

```sh
MAKEFUN_INPUT_DIR=/path/to/practice/input MAKEFUN_OUTPUT_DIR=/tmp/nono-out node main.ts
```

The default directories are `/input` and `/output`. Each input is
`iNNN/puzzle.txt` and its corresponding output is `iNNN/solution.txt`.
