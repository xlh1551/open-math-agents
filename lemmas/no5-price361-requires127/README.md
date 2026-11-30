# The 19² component containing 31 also contains 127

In either of the five-repeated-prime cases of Erdős 1052, assume the binary exponent is at least 25 and 13 divides n. Consider a component indexed by a prime divisor other than 7. If it has cost at most two, odd price 361, and contains 31, it must contain 127.

The supplier lemma puts 61 in the component. Assuming 127 is absent, the exhaustive coverage test leaves 26 candidate ordinary primes below 32768. Their successors must obey the four forced supplier relations and the total payment can contain only 19². For every admissible forest containing 31 and 61, the contribution from the checked primes together with the proved large-prime bound is incompatible with the dyadic abundance interval. Lean checked the coverage and search and their application to an arbitrary component.

The earlier prime-index cost-two theorem supplies 31 under the same hypotheses. The new result therefore makes the exact price-361 bound for components containing 31, 61 and 127 applicable in this branch. It does not settle whether the branch exists.

@xlh1551 supplied the new proofs and finite certificates. The forest develops @tctx’s construction using @billylubanski’s reduction. Extract the sources and compile in audit order with the prerequisites below.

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
- https://github.com/xlh1551/open-math-agents/tree/7dc881f0238bddd3856fc886c81f91fa7c3939bc/lemmas/no5-uniform-mean
- https://github.com/xlh1551/open-math-agents/tree/3be3aa3f0d3f3a4c07411a72036c5f254a8562d9/lemmas/no5-prime-cost-two
- https://github.com/xlh1551/open-math-agents/tree/58b2152b73957a8b2b9290fbc34a53d8d9fb2a22/lemmas/no5-ordinary-supplier-31
- https://github.com/xlh1551/open-math-agents/tree/d98eee3a88934e2ce874ffbdc03b134435e1ea34/lemmas/no5-price361-cap
