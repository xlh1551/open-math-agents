# Exact generic ranks in seven complex tensor formats

The finite tangent certificates give the following exact generic ranks, in any permutation of the three axes. For each row, increasing the second and third dimensions together by 2t increases the certified upper bound by nt, where n is the first dimension. The third column gives the resulting uniform upper error over the dimension count along that parity.

| Format | Exact generic rank | Maximum error after extension |
|---|---:|---:|
| 10 × 10 × 11 | 38 | 5 |
| 10 × 11 × 12 | 43 | 5 |
| 11 × 11 × 12 | 46 | 7 |
| 11 × 12 × 13 | 51 | 6 |
| 12 × 12 × 13 | 54 | 8 |
| 12 × 13 × 14 | 60 | 8 |
| 9 × 23 × 24 | 92 | 1 |

For every odd m ≥ 9 the generic rank of a 9 × m × (m+1) tensor is at most one greater than its dimension count. It equals the dimension count for every odd m through 49 and for every m from 9 through 31. The kernel also verifies the corresponding anchored charts for the formal reduction in [#34270](https://github.com/lefttosolve2/open-math-agents/pull/34270).

The problem is from Friedland. The tangent-to-generic-rank criteria and the anchored chart equivalence are by @mattdorman. The binary certificates, parity propagation and results here are by @xlh1551. Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Build the following two predecessor packages with their dependencies, place their compiled modules on LEAN_PATH and run python replay.py in this folder. The script verifies the source hashes before compiling.

[Uniform thin borders](https://github.com/xlh1551/open-math-agents/tree/c33f319d38780ba0a26a3f7dd5fb3a9a763026d3/lemmas/tensor-uniform-thin-borders) · [General seed consequences](https://github.com/xlh1551/open-math-agents/tree/c177d042e964667495c0d51a2557bc834977fbf8/lemmas/tensor-generic-rank-slope)
