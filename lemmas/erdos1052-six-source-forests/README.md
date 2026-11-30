# The six source forests for Erdős 1052

In the two cases of @billylubanski's reduction, the distinguished primes are 2 and five repeated odd primes. For each distinguished prime s, let E be its exponent in n. Start with the ordinary prime factors of 1+s^E and follow ordinary prime factors of each successor r+1. Ordinary primes are the odd prime divisors of n that occur once.

Every ordinary prime belongs to exactly one of these six forests. It has a unique supplier in the unitary divisor sum. Tracing suppliers backwards through ordinary primes strictly increases their size, so the chain ends at one of the six distinguished primes. The proof also gives an exact identity for each forest. Multiply 1+s^E by all its ordinary successors r+1. This equals the product of the ordinary primes in the forest times the powers of the distinguished primes supplied by that forest and its source. Across the six forests, the exponent supplied at each prime q is exactly its exponent in 2n.

The single-occurrence case for the binary source now has three possible terminal primes. Each component indexed by a divisor d > 1 of the exponent of 2 that uses only one repeated odd prime occurrence must contain 7, 31 or 43 as a terminal. There are at most three such components. For each possible odd payment the kernel checks a rational lower bound on the product of (r+1)/r. Without these three terminals the only small terminal whose successor is a pure power of two can be 127. The remaining Mersenne primes and the one possible paid terminal together contribute too little.

When 7 divides the binary exponent, its entire index-7 component is the single prime 43. Its successor is 44, and its odd payment is 11. If the exponent at 11 is 2 modulo 4, its own source supplies 61, whose successor supplies 31. Neither prime can then appear in any binary component, reducing the single-occurrence maximum to two. The improved unconditional count gives 7 times the number of nontrivial divisors of the binary exponent at most 183 plus the sum of the five odd exponents. The uniform upper bound on the binary exponent remains open.

@xlh1551 supplied the new proofs. The graph generalizes @tctx's fixed-257 construction. Extract sources.tar.xz and compile the modules in the order in audit.txt using the linked prerequisites.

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
