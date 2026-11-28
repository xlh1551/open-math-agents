# Exact generic ranks in five six-slice tensor families

For every m ≥ 6 and 0 ≤ d ≤ 4, the generic complex CP rank of 6 × m × (m+d) is exactly the ceiling of 6m(m+d)/(2m+d+4). The result holds in every permutation of the dimensions. Generic means that the tensors of this rank contain a dense open subset of the complex tensor space. TensorSixFiveGaps.five_gaps is the combined theorem.

| Long-axis gap | Generic rank |
| --- | --- |
| 0 | 3m−4 for m = 6, 7, 8, 9, then 3m−5 |
| 1 | ⌈6m(m+1)/(2m+5)⌉ |
| 2 | 3m−2 |
| 3 | 18 for m = 6, then 3m−1 |
| 4 | 3m |

The gap-one case was proved in the earlier consecutive-family package. Each other family starts from small tangent configurations which achieve the dimension lower bound. A second matrix checks that a new two-wide strip can be filled while the previous central box is preserved. Adding two to both long axes costs six additional rank-one summands. The ceiling rises at exactly the required rate from the specified starting sizes. The eleven new tangent configurations have binary right inverses. Ten new strip witnesses use independently checked integer products modulo 31. The single table contains all eligible interval sizes, including the changes of formula for gaps zero and three.

Use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Build the earlier proof package and its dependencies, add their compiled module directories to LEAN_PATH and run the included replay.py. Its topological ordering interleaves the readable geometric proofs with the finite modules that require them. The manifest and split archive contain the additional certificate sources with SHA-256 hashes.

Friedland formulated the generic-rank problem. The geometric dimension bound and the width-two growth argument are due to @mattdorman. The finite points, generalized rectangular checker and proof assembly for these five families are by @xlh1551. [Prior dimension and rank bounds](https://github.com/xlh1551/open-math-agents/tree/07599536d792fd1b2192a97c53a0aeb046ba95a2/lemmas/tensor-rank-restriction-bounds) · [Geometric criterion](https://github.com/lefttosolve2/open-math-agents/pull/3300) · [Growth theorem](https://github.com/lefttosolve2/open-math-agents/pull/13485)
