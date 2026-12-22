# Exceptional exponents for upper-side divisor gaps

**Erdős 1052 remains open.** This package proves a conditional estimate for how often a divisor of 2^e + 1 can lie close to a power 2^c with 2c > e. It includes all six stages of the arithmetic argument from Aspen through Sorrel.

## Main finite result

Write e = v₂(n), the exponent of 2 in n. Fix the project's cost limit k and assume the negation of `BirchAlternative k`. There is a threshold b depending on k. For any natural T > 0 with 100 T² ≥ b, choose an integer H ≥ 0 with 2^8860 H^16 < T³. There is a **single set E of integer exponents** in [0, T³] satisfying

    |E|^16 ≤ 2^8860 T^45,       H |E| < T³.

For every pair n, S satisfying `anchorData k n S` with e ≤ T³ and e outside E, the following holds simultaneously for every divisor 1 < d < 2^e + 1 of 2^e + 1 and all natural c, L with 2c > e and 2L + 2 ≤ T².

    (d − 2^c)² > L · 2^c.

See `sorrel_forest` in SorrelForest.lean. H = 0 always suffices for the cardinality estimate. Taking H positive makes the bound on the fraction explicit.

For X = T³, the size bound is O(X^(15/16)) and L can have order X^(2/3). The fraction of exceptional indices among **all integer exponents up to X** therefore tends to zero. We have no lower bound on the number of qualifying n or their distinct exponents. In particular, the exceptional set might still contain every exponent arising from such n. The constants are large, and this interpretation concerns growth as X increases.

The Linden result complements this estimate. Subject to the same cost and Birch assumptions, it gives a weaker lower bound for every sufficiently large exponent arising in the problem, including any that remain exceptional here. See ../linden/README.md.

## Scope of the Lean verification

The argument starts with the explicit arithmetic input `IvyInput e` and primality of e. The finite statements `sorrel_exceptions`, `sorrel_squares` and `sorrel_density` use these hypotheses only when applying the estimate. The exceptional set can be constructed before choosing e.

The portable forest transfer checks the implication from the seven earlier hypotheses listed in the Ivy README, plus eventual primality. The latter is the first component of `BirchResidual` in the original `birch_eventual` theorem. The package takes these eight statements as hypotheses over abstract parameters. Their original forest proofs were checked separately. The portable build does not rebuild that development. Neither a general bound on the cost nor the exclusion of the Birch alternative has been proved here.

## Counting argument

For a positive M, consider prime e > 100 M satisfying the arithmetic input. A sufficiently small gap forces a factorization df = 2^e + 1 with e = a + c, a < c, u = c − a and

    d + 2^u f = 2 · 2^c + q,     9 ≤ q ≤ M.

1. **Count q.** The input gives e ≤ 4 · 2^u + q + 4, so 2^u > 20 M. Also qf ≡ 1 modulo 2^u. After dropping its low bit, f has a short block w in the word set of Ivy. For m = ⌈log₂(2M)⌉ the congruence q(2w + 1) ≡ 1 modulo 2^(m+1) admits at most one q ≤ M for each w. This yields at most D = ivySize(M) choices of q, with D^32 ≤ 2^253 M^15.
2. **Count u.** The Linden bound gives u < U = 2^264 D.
3. **Count e.** The digit rule on f − 1 implies f ≡ 1 modulo 3. Every prime divisor p of f has e dividing p − 1. Induction on f gives f ≡ 1 modulo e, including repeated factors. Fermat's theorem then gives d ≡ 3 modulo e. Squaring the excess equation shows that e divides

       K(q,u) = (3 + 2^u − q)² − 8 · 2^u.

   The inequality 2^u > 20q ensures 0 < K ≤ 2^(2u). Thus each pair (q,u) contributes at most 2u distinct primes.
4. **Combine.** The resulting set of potentially exceptional primes has size at most 2DU². Its 32nd power is at most 2^17687 M^45. Set M = T², include all exponents up to 100 T² and restrict to [0, T³]. The result is the finite estimate above.

SorrelOrder.lean reuses the project's `index_order` from FiveNoFiveBinary.lean and `fir_order` from FirIndex.lean under local names. The cardinality proofs are symbolic and do not enumerate the enormous sets.

## Rebuild the package

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH and the pinned Mathlib build and its packages on LEAN_PATH. Run from the extracted root.

```bash
bash ember-next/sorrel/verify-all.sh
```

The script verifies the six manifests and recompiles 59 modules in a fresh directory under TMPDIR. It compares the 202 theorem reports with the archived logs, checking that the only reported axioms are propext, Classical.choice and Quot.sound. The combined archive includes every required Lean source file beyond Mathlib. To inspect the new finite count, start with SorrelDivisor.lean and SorrelDensity.lean.
