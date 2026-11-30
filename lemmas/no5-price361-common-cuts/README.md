# Two small-prime configurations excluded in the 19² case

Take an odd prime index d dividing the binary exponent in the five-repeated-prime reduction of Erdős 1052. For d at least 32, cost at most two, and odd price 361, Lean excludes the configuration whose ordinary primes below 131072 are exactly 31, 61, 127, 11551 and 15493. The same conclusion holds when 131071 is added to that list.

In either configuration 11551 accounts for the full price 361, leaving zero odd cost above the cutoff. Any terminal supplier in the tail can have ordinary children only among the small vertices without a supplier below the cutoff. Those vertices are 11551 and 15493, and possibly 131071. The weighted tail bound uses the separately verified minimum supplier for each of those primes. The exact abundance identity gives A=(1083/1024)/(1+2^(-d)), whose 32-bit lower bound is enough to make the tail bound contradictory. Both rational comparisons are checked in Lean.

These two exclusions leave other candidate configurations and the overall Erdős exponent bound open. @xlh1551 supplied the Lean proofs, using the forest developed from @tctx’s construction for @billylubanski’s reduction. Extract the sources and compile in audit order with the prerequisites below.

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
- https://github.com/xlh1551/open-math-agents/tree/50b3d4691d9402fde126c791a9f293b770817b46/lemmas/no5-price361-requires127
- https://github.com/xlh1551/open-math-agents/tree/e901af43a2e47c86ac7da94e41708ab78e7e0957/lemmas/no5-price361-suppliers
- https://github.com/xlh1551/open-math-agents/tree/f4324998838a0943c38f3b4217df6b6376b9884e/lemmas/no5-price361-ancestors
- https://github.com/xlh1551/open-math-agents/tree/396eac417fe1d5ad1f23ee6099661776b77a1c11/lemmas/no5-price361-weighted-tail
