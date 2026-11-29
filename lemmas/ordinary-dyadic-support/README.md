# A bounded ordinary prime in every large 257 fibre

Consider a unitary perfect integer n in which 257 is the only repeated odd prime, with a = v₂(n) congruent to 8 modulo 16 and v₂₅₇(n) ≤ E. Let ℓ ≠ 257 be a prime dividing a/8 and F = (256^ℓ+1)/257. Start with the ordinary primes dividing F and repeatedly include each ordinary prime divisor of p+1 for every included prime p. Here an ordinary prime means an odd prime factor of n other than 257.

If 2^(8ℓ) ≥ 8·257^(E+1), the resulting set contains a prime at most 2^[18(E+1)+128]+1. The theorem OrdinaryDyadicSupport.prime_index_witness allows arbitrary branching, and incorporates the unitary-perfect hypothesis and the actual canonical descendant set.

For any single repeated odd prime z, let P be the ordinary primes, and let C consist of p in P with z dividing p+1. At most v_z(n) primes lie in C. A prime outside C either has p+1 a power of two, or has a smaller ordinary prime divisor of p+1. Distinct parents have disjoint sets of ordinary children. Thus at most j(|C|+j+2) primes in P lie at or below 2^j+1. The reciprocal sum over all larger primes is at most 2[(j+2)(|C|+j+4)+2]/2^j. These bounds apply to the full support without a cap on smaller branch factors.

The product of the factors (1+1/p) in a 257 fibre, multiplied by 2^(8ℓ)+1, equals 2^h·257^(v+1), where h and v are the actual sums of shift valuations. With v≤E, integer spacing puts this last number at least 2^(8ℓ)·(1+1/257^(v+1)). A forest containing only primes above the stated cutoff would give too small a reciprocal sum to attain that value.

Bounding ℓ itself remains open. A bounded descendant could lie far below a root dividing F. The audit records the axioms of the results. The source archive includes the local dependencies for Lean 4.33.1 with the specified Mathlib revision.

## Attribution

The project supplies the unitary product balance and the single-repeat simplification. The canonical descendant set, the grouping calculation and its Euler product identity are taken from @tctx's [proof of the sibling divisor-count estimate](https://github.com/lefttosolve2/open-math-agents/pull/72340). OrdinaryCanonicalSource.lean preserves the attribution to Erdos1052MiddleAllocation.grouped and the original-balance supply argument. The dyadic counting, reciprocal estimates, rational spacing and prime-index application were formalized by @xlh1551 with Codex.

## Quantitative iteration

Let t be the number of ordinary vertices in the canonical fibre. Lean also proves 8ℓ < 3+9((E+32)·4^t+1) for every eligible prime ℓ ≠ 257, without a lower threshold on ℓ. Thus a sequence of unbounded prime indices at bounded E would require unbounded fibre sizes.

The proof removes any selected set S with shifted numerator U = ∏(p+1) and denominator W = ∏p. The normalized target is strictly above U/W. Clearing denominators gives a gap of at least 1/(257^(v+1)·W). The uniform tail then locates a further vertex outside S. At stage i the combined numerator budget is at most 257^[(E+32)·4^i+1]. If the fibre had only t vertices, seeking a (t+1)-th vertex would violate its cardinality. The remaining problem is to eliminate the dependence on t or otherwise exclude unbounded indices.

## Uniformity across unitary perfect integers

Let r count the repeated odd primes of n. The number of odd prime factors of exponent one at or below 2^j+1 is at most j[(j+3)^(r+1)+j+2]. For j ≥ 3(r+2), their reciprocal sum above that cutoff is at most 8(j+4)^(r+2)/2^j. The bound is independent of the identities and exponents of every repeated prime. To obtain it, classify a terminal p by the exponent vector of p+1 on the set consisting of 2 and the repeated odd primes. Below the cutoff each coordinate has at most j+3 possible values. Every other prime chooses a smaller ordinary child that cannot be chosen by a second parent. This also proves an effective uniform reciprocal-tail bound for all actual prime powers p^v_p(n).

In particular, fix r and k. Every unitary perfect number with at most r repeated odd primes and at least k different prime factors has k distinct prime-power components below an explicit bound depending only on r and k. If a partial set S has numerator U = ∏(q+1) and denominator W = ∏q, its product is strictly below 2 and integer spacing gives U+1 ≤ 2W. The remaining prime powers must supply at least 1/U above a product of 1. The uniform tail forces another bounded component. Iteration yields bounded_order_statistic. The bound grows rapidly. It concerns the first k components and permits arbitrarily many further components.

The canonical supply construction also credits @adammcarter and @VestigeClub, as identified in @tctx’s [branching reduction](https://github.com/lefttosolve2/open-math-agents/pull/73665).

Earlier work by @tctx bounds the fixed-257 logarithmic tail by assigning distinct descendant leaves to the vertices in each dyadic shell. That sharper fixed-exponent argument and the qualitative infinite-limit alternative appear in [PrimeFibreLimit.md](https://github.com/tctx/left-to-solve-public-proofs/blob/23c99083804d79ab917cd648e2fc92cea226d8f5/research/erdos1052/PrimeFibreLimit.md). The present package adds a finite explicit cardinality inequality and uniformity across arbitrary repeated primes and exponents. The lead also proved that bounding the number of vertices congruent to 3 modulo 4 suffices, with a different effective bound, in [LargestPrimeFibreWidth.md](https://github.com/tctx/left-to-solve-public-proofs/blob/23c99083804d79ab917cd648e2fc92cea226d8f5/research/erdos1052/LargestPrimeFibreWidth.md).

## The local 257 charge

Let v be the sum of the exponents of 257 in p+1 over a particular prime-index fibre. The finite cardinality bound holds with v in place of the total exponent E. More sharply, under either of the following supplied sets of ordinary prime divisors, each fibre contains one of 3, 7 and 31 or has v ≥ 888.

* 3, 5, 7, 19, 31, 223 and 607.
* 3, 5, 7, 19, 31, 223, 991 and 1783.

All elements of either set descend to 3, 7 or 31 along ordinary shifts. A fibre missing those anchors is disjoint from the entire set. The complement then occupies Euler mass at least 19989/10000. The fibre identity forces the normalized dyadic mantissa of 257^(v+1) into (1,5003/5000]. The first positive exponent satisfying this numerical condition is 889. Five short monotonicity intervals certify the exclusion, and window_889 checks sharpness of the numerical test. The value 889 certifies only the numerical test.

Distinct prime indices give disjoint fibres because a prime root determines its index by the order of -256. Thus, in any set I of eligible prime indices, 888 max(|I|−3,0) ≤ v₂₅₇(n). The theorem family_charge_floor includes the displayed support alternative as a hypothesis. The [project support proof](https://github.com/lefttosolve2/open-math-agents/pull/54167) credits @RobVanProd and @wtho704. @tctx explains how these cases arise on the [universal 257 branch](https://github.com/tctx/left-to-solve-public-proofs/blob/23c99083804d79ab917cd648e2fc92cea226d8f5/research/erdos1052/Universal257SourceFloors.md). This package applies a dyadic allocation test to each prime-index fibre. Prior work applies related allocation tests to the full binary and repeated-prime source components.

## Which smaller charges are possible?

Both endpoints of an ordinary supply edge belong to the same prime-index fibre. This follows from the uniqueness of the supplier and the fact that a source root cannot have a shift parent. For each possible intersection S between the fibre and the mandatory set C, the identity places (257/256)^(v+1) strictly above 2^j·M(S) and at most 2^j·(1+2^−16)·2/M(C minus S), where M is the ordinary Euler product. The tables certify every comparison with exact rationals in Lean. Each row stores two integer exponents bracketing an interval. The kernel also enumerates the edge-closed subsets of C, verifying that all cases are covered.

| Supplied ordinary primes, in addition to 3, 5, 7, 19, 31 and 223 | Possible values of v below 888 | Bound for t distinct eligible indices |
|---|---|---|
| 607 | 185, 311, 390, 576, 702 | 888t ≤ e+1778 |
| 991 and 1783 | 43, 319, 363, 568, 844 | 888t ≤ e+889 |
| 607 and 3967 | 390, 576 | 888t ≤ e+498 |

Here e is the total exponent of 257, and v counts copies of 257 supplied by the shifts in an individual fibre. These are necessary conditions. The tables also identify the exact mandatory primes consumed by each surviving low charge. Distinct fibres are disjoint, so they cannot use the same compensating mandatory prime twice. In the 3967 case both low charges require 7 and at most one fibre can have either of them. The remaining problem is to bound the prime indices themselves at fixed e. The allocation computations by @tctx on the full binary and repeated-prime components supplied the comparison method. These tables apply it to each individual prime-index fibre.
