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
