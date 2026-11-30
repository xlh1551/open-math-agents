# Every nontrivial divisor of the binary exponent consumes an odd prime occurrence

Let a = v₂(n) in either of the two five-repeated-prime cases of Erdős 1052. For every divisor d > 1 of a, the descendants of Φ_(2d)(2) include an ordinary prime r for which r+1 is divisible by one of the five repeated odd primes. Since these descendant sets are disjoint, the number of positive divisors of a minus one is at most the total multiplicity of the five repeated odd primes in n. The statement also covers indices with arbitrarily many prime factors and arbitrary powers in their factorization.

The squarefree case uses the earlier proof that a direct successor supplies a repeated prime congruent to 2 modulo 3. For a nonsquarefree index, put b = d divided by the product of its distinct primes. Möbius inversion isolates the factor (1+2^(-b)) or its reciprocal in Φ_(2d)(2)/2^φ(d). Every remaining factor with a nonzero Möbius exponent has index at least 3b, so a geometric series bounds their combined effect. If the normalized value is above one, excluding 3 from the forest makes its product too small to reach the next power of two. If the value is below one, the required product exceeds the proved upper bound for a forest whose terminal primes are all Mersenne primes. Both cases require a repeated odd prime.

@xlh1551 supplied the proof and formalization. The hypotheses stem from @billylubanski's reduction, and the descendant construction generalizes @tctx's fixed-257 fibre. The absolute upper bound on a remains open.

Extract sources.tar.xz and compile in the dependency order in audit.txt with the linked prerequisites.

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
