# The only divisor component of cost one

In the two five-repeated-prime cases of @billylubanski’s Erdős 1052 reduction, assume that a = v₂(n) is at least 25 and 13 divides n. For any divisor d > 1 of a, its binary component spends at most one repeated odd prime occurrence exactly when d = 7. At d = 7 the component consists of 43, and the factor 43 + 1 = 4 · 11 accounts for its entire odd cost. Every other such divisor spends at least two occurrences.

For a component of cost one there are six possible odd payments. For each payment a divisibility argument bounds every vertex below 32768 by an explicit list, with between 20 and 28 entries. Lean checks each list and exhaustively checks the permitted subsets. Each small vertex requires all its ordinary prime children. Two vertices cannot supply the same ordinary child, and at most one can supply the odd payment. Four pairs have forced suppliers. For the unlisted larger vertices a bound on the reciprocal abundance depends only on the number of small vertices without small parents and the unspent payment. Exact integer comparisons then exclude all subsets containing 7 or 31. The earlier theorem shows that the only remaining possible index is 7. The proof applies even to forests containing arbitrarily large primes.

If τ(a) counts the positive divisors of a and V is the sum of the five repeated odd exponents, the binary components spend at least 2(τ(a)−1) minus one when 7 divides a, and at least 2(τ(a)−1) otherwise. Combining this with the higher-cost bounds gives 7(τ(a)−1) ≤ 181 + V when 7 divides a and ≤ 180 + V otherwise. The project’s uniform upper bound for a remains open.

@xlh1551 supplied the new proofs and the exhaustive certificates. The forest construction extends @tctx’s fixed-257 construction. The archive contains every new Lean source in full. The dependency order, SHA-256 digests and axiom reports are in audit.txt.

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
