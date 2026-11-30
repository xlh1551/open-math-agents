# Small terminal primes in the divisor forests of Erdős 1052

In either five-repeated-prime case of @billylubanski's reduction, let a be the exponent of 2 in n and V the sum of the exponents of the five repeated odd primes. For every divisor d > 1 of a, start at the prime factors of Φ_(2d)(2) and follow ordinary prime divisors of their successors. Count how many times the five repeated odd primes occur in successors across this component, with multiplicity.

If a component uses just one occurrence, it contains a terminal prime among 7, 31, 37, 43, 67 and 127. A terminal is a prime whose successor has no ordinary prime divisor. Different components are disjoint. At most six components can therefore use one occurrence. At most 13 use two or fewer and at most 20 use three or fewer. At most 49 use six or fewer, since each must contain one of 49 candidate primes below 32768. The resulting global bound is

    7 (number of positive divisors of a − 1) ≤ 186 + V.

For instance, if a has 101 divisors, then V is at least 514. The upper bound on a itself remains open.

The proof compares two estimates of the product of (r+1)/r over each forest. Separating the allowed odd payments from the dyadic multiples of normalized cyclotomic factors gives a lower bound. If all terminal primes are large, an upper bound follows by charging each nonterminal to a child. A terminal whose successor is a power of two contributes to a geometric series, and there are at most as many other terminals as there are odd occurrences. Combining the bounds forces a small terminal. The integer certificates and the prime lists are checked in Lean.

@xlh1551 supplied the certificates and proofs. The forest generalizes @tctx's fixed-257 construction. Extract sources.tar.xz and compile the files in the order in audit.txt with the linked prerequisites.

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
