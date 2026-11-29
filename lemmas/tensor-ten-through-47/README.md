# Exact and bounded generic ranks of ten-slice complex tensors

For tensors of shape 10 × m × (m+1), m ≥ 10, let e be the ceiling of 10m(m+1)/(2m+9). The generic complex rank is at least e and at most e+2. For every m from 10 through 47 it equals e. Any permutation of the three dimensions has the same rank. The individual format 10 × 48 × 49 also has exact rank 224.

The argument combines finite tangent matrices at specific widths with propagation by two widths. The kernel checks each displayed rank and the arithmetic selecting the starting width. Friedland posed the dimension-count problem. @mattdorman developed the chart equivalence and geometric upper and lower bounds. @xlh1551 proved width-two propagation, found and certified the finite witnesses, and assembled the ten-slice estimates.

The package also contains a separate result for the difficult width 154. The explicit 161-by-162 binary matrix of residual rows from the shared-point construction has a kernel-verified right inverse. Linking those rows to the tangent spaces of the 22 individual coordinate blocks remains open in Lean. The original numerical certificate and an independent row checker are [available here](https://github.com/xlh1551/open-math-agents/tree/e41b6e2666b051ce4082e07eaffad78fdd8b2bd0/lemmas/tensor-ten-154-shared).

Expose the pinned Lean, Mathlib and compiled project reductions on PATH and LEAN_PATH, then run python3 replay.py. The witness generator reconstructs the exact large Lean tables from the selected tangent columns and checks every coordinate row in Python. Replay then checks their SHA-256 digests and compiles every local source in dependency order. The main declarations and axiom reports appear in audit.txt.

[Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [General width-two proof](https://github.com/lefttosolve2/open-math-agents/pull/109703)
