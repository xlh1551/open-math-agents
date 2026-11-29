# Generic rank of 9 × 32 × 33 complex tensors

The generic CP rank is 132, in any ordering of the axes. The proof verifies all 9,504 tangent coordinates of a 132-point configuration. The rectangular growth theorem then gives the dimension-count rank for every even middle dimension from 32 through 102, and bounds later even ranks to within one of the dimension count.

NineEven32Rank.lean states the unconditional rank results. NineOdd51Propagation.lean proves the two remaining propagation implications, conditional on a spanning witness at middle dimension 51 or 104 respectively. The folder includes the small binary input witness, its chosen columns, and the script that rebuilds and multiplies the right inverse before writing the 39 checked Lean tables. All 39 generated sources are compared against their SHA-256 hashes.

To replay, use the project's pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Include the compiled registered reduction from #34270 and its pinned dependencies in LEAN_PATH, put the pinned lean on PATH, then run python replay.py. The included Submission.lean is the unchanged source of #109703 and imports that parent reduction.

Friedland posed the problem. The tangent-chart equivalence, rectangular growth construction and geometric rank bounds are by @mattdorman. The binary witnesses, rank transport, four-slice propagation and assembly are by @xlh1551. The generic-rank definition comes from Formal Conjectures and retains its license header.

[Registered parent #34270](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [Regular growth proof #109703](https://github.com/lefttosolve2/open-math-agents/pull/109703) · [Geometric rank bounds #3300](https://github.com/lefttosolve2/open-math-agents/pull/3300)
