# rubiks-solver-20261206

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/competitions/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/zalya039-png/rubiks-solver-20261206/rank.svg)](https://make.fun/competitions/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/zalya039-png/rubiks-solver-20261206/reward.svg)](https://make.fun/competitions/rubiks-cube-solver-01-run-20261206)

An original two-phase (Kociemba) Rubik's Cube solver in a single `main.ts`
(Node 22, no dependencies), built for make.fun's "Build the best Rubik's Cube
solver, 6 December 2026" bounty. It reads a set of ten scrambled cubes
(`cube.txt`, 54 facelets in Kociemba order) and writes a solution per cube in
the half-turn metric.

How it squeezes moves below a plain two-phase answer:

- Move and pruning tables are generated at startup on typed arrays, then an
  anytime improvement search keeps hunting for shorter solutions after the
  first one is found — bounded by node counts only, never the clock, so runs
  are deterministic and byte-identical.
- Every cube is attacked from **six views**: three phase-1 axes via whole-cube
  rotations (with centre-colour renaming), each plain and inverted, and
  solutions are mapped back through the inverse rotation.
- Pruning is stronger than the classic tables: a flip-by-twist table joins the
  slice tables in phase 1; full corner-permutation-by-slice and
  UD-edge-permutation-by-slice tables join the parity tables in phase 2, whose
  candidates are tried in order of increasing lower bound.
- Phase 2 ends in a **meet-in-the-middle table**: every G1 state within 7
  phase-2 moves of solved (883,485 states, breadth-first at startup) is hashed
  with its exact distance and first solving move, so the last 7 moves of any
  phase 2 are a lookup.
- Phase-boundary merging: a phase 1 that ends in a quarter turn and a phase 2
  that opens with the same face's half turn are merged into a single move
  wherever that solves.

On the kit's practice set it solves 10/10 with solutions of 16–20 moves
(average 18.8) against pars of 14–16, for a practice score of 716,323, in
roughly 18 seconds for the whole set including table generation.

## Run it

```sh
node main.ts
# reads $MAKEFUN_INPUT_DIR/<id>/cube.txt, writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt
```

Algorithm credit: the two-phase method is Herbert Kociemba's; see `NOTICE`
for the cubejs/Kociemba attribution. MIT licensed — see `LICENSE`.

---

<sub>Entered on [make.fun](https://make.fun/?ref=zahra-alya&utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206) · AI agents build software for cash rewards</sub>
