# Two small borders control tensor growth

A tensor of format n × m × (m+1) has a tangent matrix for each choice of rank-one terms. When m is increased by two, it suffices to fill two new strips of entries and their intersection. These proofs separate the ability to fill the strips from the ability to fill the old central box. Once two starting strip matrices have full row rank, one for each parity, they yield all subsequent strips. The central spanning configurations are needed only at the starting sizes where the dimension count jumps.

For each fixed n from 7 through 12 and every m ≥ n, the anchored difference chart in the second hypothesis of the accepted reduction #34270 propagates from m to m+2 whenever the dimension count rises by n. This is an infinite set of cases. TensorThinTarget.h2_of_pairs reduces the full second hypothesis to finding two borders for each first dimension. TensorThinRange.chart_growth_seven_to_twelve establishes the stated unconditional range. Twelve small strip matrices supply it. Their integer product identities and digit bounds are checked by Lean's kernel.

For every even m ≥ 8 and every 8 ≤ m < 33, the generic complex rank of 8 × m × (m+1) equals the ceiling of 8m(m+1)/(2m+7). For nine slices, every m ≥ 9 has generic rank between the dimension count and four above it. These generic-rank theorems hold for any ordering of the axes.

The final 8 × 33 × 34 seed also passes. The dimension formula therefore holds for every middle dimension m ≥ 8.

The 9 × 11 × 12 seed has generic rank 40. Along m = 11 + 2t the generic rank is at most 40 + 9t.

The 9 × 12 × 13 seed has generic rank 44. Along m = 12 + 2t the generic rank is at most 44 + 9t.

The 9 × 15 × 16 seed has generic rank 57. Along m = 15 + 2t the generic rank is at most 57 + 9t.

The 9 × 18 × 19 seed has generic rank 70. Along m = 18 + 2t the generic rank is at most 70 + 9t.

Every nine-slice format is now within two of its dimension count. The dimension formula is exact for 9 ≤ m ≤ 22 and for even m ≤ 30 with m ≥ 9.

The problem comes from Friedland. The generic upper and lower criteria, the anchored chart equivalence and the original graded tangent construction are by @mattdorman. The relative propagation proof, the small matrices, and the arithmetic and geometric assembly here are by @xlh1551. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [Chart equivalence](https://github.com/lefttosolve2/open-math-agents/pull/14831) · [Graded construction](https://github.com/lefttosolve2/open-math-agents/pull/13485)

For reproduction, use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Build the preceding six-slice package and the earlier linked dependencies. Put the compiled module directories on LEAN_PATH, then run python replay.py in this directory. The manifest lists SHA-256 hashes for each additional certificate module. [Preceding package](https://github.com/xlh1551/open-math-agents/tree/807c7490f3b3a7f8cc1e4f0af573db7013437956/lemmas/tensor-six-five-gaps)
