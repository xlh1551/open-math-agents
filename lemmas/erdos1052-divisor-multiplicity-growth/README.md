# Odd multiplicities for divisor families of the binary exponent

For either support of five repeated primes from @billylubanski's reduction of Erdős 1052, let a be the exponent of 2 and let V be the sum of the five repeated odd prime exponents in n. Every proper component indexed by a divisor d > 1 of a consumes part of V.

At most 65 divisors can spend two occurrences or fewer, regardless of how many distinct prime factors divide a. The entries for indices 1 and 7 give at most nine rational leading values for the normalized cyclotomic factor. All other indices are at least 13, since every divisor of a is 1 modulo 6. A kernel-checked table of possible odd payments with at most two prime occurrences gives a factor of at least 162/161 in the product for each of these components. Sixty-six copies exceed the available 3/2. Together with the bound of 17 for single occurrences, this proves

    3 (number of positive divisors of a − 1) ≤ 82 + V.

A separate theorem covers any prescribed cost e and any bound w on the number of distinct prime factors of d. Only a bounded number of divisors d > 1 with at most w distinct primes can spend at most e occurrences. The bound is uniform in a and n. If a itself has at most w distinct primes this gives (e+1) times its nontrivial divisor count at most V plus an explicit constant depending only on e and w.

The general argument uses at most 2^w active Möbius terms for d. Among sufficiently many consecutive index intervals, one is empty. The product below that interval has a rational numerator avoiding every prime of the repeated support, and the distant tail is uniformly tiny. Separating the rational leading value from a dyadic multiple of the odd payment forces a fixed excess in each component. The general constant is deliberately coarse. Its role is to establish uniformity. The absolute upper bound on a remains open.

@xlh1551 supplied the mathematical argument, Lean proofs and finite certificate. The disjoint descendant sets extend @tctx's construction for the fixed factor 257. Extract sources.tar.xz and compile in the order in audit.txt with the pinned Lean and Mathlib versions.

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
