# Rubik's Cube solver

A from-scratch Kociemba two-phase solver in plain JavaScript: it enumerates
multiple phase-1 solutions, solves phase 2 optimally for each, also solves the
inverse cube, and keeps the shortest result. Deterministic node budgets only —
no clocks, no randomness, no dependencies.

Run it with Node 22 (it reads `/input/i001` … `/input/i010/cube.txt` and writes
`/output/<id>/solution.txt`):

    node main.ts
