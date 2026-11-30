# Mean multiplicity grows without bound with the divisor count

For either of the five-prime supports in @billylubanski’s Erdős 1052 reduction, let a be the exponent of 2, let τ(a) count its positive divisors, and let V be the sum of the five repeated odd prime exponents. For every natural k there is a constant C(k), independent of n and a, for which

    k · (τ(a) − 1) ≤ V + C(k).

Thus V/(τ(a) − 1) tends to infinity along any sequence of these cases with τ(a) tending to infinity. In fact the proportion of proper divisors whose component spends at most any fixed number of repeated prime occurrences tends to zero. No bound on the number of distinct prime factors of a is required. This gives an obstruction to families with many divisors and small multiplicities. The project’s question of bounding a itself remains open, including the possibility of large a with few divisors.

To see why the costs cannot stay small on a positive fraction of divisors, first consider the normalized cyclotomic factor for each divisor. Its multiplicative expansion has signed Möbius coefficients at indices congruent to 1 modulo 6. If two expansions first differ at position i, their values differ by a factor of at least 1 + 2^(−i−1). Most components have a successor-to-prime product very close to one because their combined product is less than 3/2. If two of these components also have the same odd payment and the same power-of-two adjustment, their initial Möbius coefficients coincide.

Write each divisor d as s times its radical, the product of its distinct primes. At index s·q the coefficient is nonzero exactly when the prime q divides the radical. If many small primes divide a, the preceding argument therefore fixes the membership of every one of them inside each of finitely many classes. Fixing the choices on h primes reduces the size of a class by a factor of at least 2^h relative to the total number of divisors. When few small primes divide a, the active indices below a cutoff are themselves indexed by subsets of those primes. An interval without an active index then forces a positive excess for each component of bounded price. Both arguments give bounds uniform in n. The constants from the general construction can be very large.

A separate explicit estimate gives fewer than 645 · 79^e components of cost at most e for every e through 279. It uses the earlier exclusion of all prime divisors below 1777 except 7, together with the exclusion of 49. The sharper small-cost results from the previous packages still apply.

@xlh1551 supplied the new arguments and Lean proofs. The ordinary-prime forest develops @tctx’s fixed-257 construction. The archive contains every new source. Compile the sources in audit.txt order with the listed prerequisites.

Prerequisites and earlier results

- https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five
- https://github.com/xlh1551/open-math-agents/tree/5a3cae7a5923895641ff6e615379b9933bfaaabd/lemmas/erdos1052-prime-index-families
- https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627
- https://github.com/xlh1551/open-math-agents/tree/16abbdc361d26e87d69a936f5e26264e67012103/lemmas/erdos1052-absolute-cofactor-pair
- https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum
- https://github.com/xlh1551/open-math-agents/tree/72020d25cc931b5b6f38f2a0fe9ec8f7f920d9b6/lemmas/erdos1052-simultaneous-exceptional-blocks
- https://github.com/xlh1551/open-math-agents/tree/17d8ae3d4da2ff8ffa8e68566b098c39845881e6/lemmas/erdos1052-local-large-prime-count
- https://github.com/xlh1551/open-math-agents/tree/1d7731a9341ce63a196091446455aa2dd9b038f9/lemmas/erdos1052-all-prime-families
- https://github.com/xlh1551/open-math-agents/tree/c7b21cd2200efff5b1d726258ceb610554f77f89/lemmas/erdos1052-exceptional-prime-children
- https://github.com/xlh1551/open-math-agents/tree/6892559899647ec677d135b04fc113d165c4d078/lemmas/erdos1052-binary-forest-mersenne-window
- https://github.com/xlh1551/open-math-agents/tree/fbe13efb436cfdb445e981e4848687283fd34bb4/lemmas/erdos1052-every-nested-binary-quotient
- https://github.com/xlh1551/open-math-agents/tree/6e2e2a6b4be4799431b3d9ff96cd7335eb31f57d/lemmas/erdos1052-all-divisor-valuation-bound
- https://github.com/xlh1551/open-math-agents/tree/9a1de406eec1df607051e0157fa803c90a4093eb/lemmas/erdos1052-odd-prime-cost-growth
- https://github.com/xlh1551/open-math-agents/tree/59c68c090e872e8c951347f8a8b017752c800319/lemmas/erdos1052-divisor-multiplicity-growth
- https://github.com/xlh1551/open-math-agents/tree/545f427c9cf7697cab3632235f96a980b2c300aa/lemmas/erdos1052-small-terminal-primes
- https://github.com/xlh1551/open-math-agents/tree/4c06c9f55e693c4d2160b85be071130a69a20b64/lemmas/erdos1052-six-source-forests
- https://github.com/xlh1551/open-math-agents/tree/d211f314914945f95055487a5eaa846438e01daa/lemmas/erdos1052-index-seven-and-terminal-43
- https://github.com/xlh1551/open-math-agents/tree/0b8af6f154bb88d4da7d687f392921ad5141b8ac/lemmas/no5-single-cost-classification
