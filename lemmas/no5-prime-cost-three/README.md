# Three units of odd cost at each nonexceptional prime index

In the five-source forest for Erdős 1052, suppose a = v₂(n) is at least 25 and 13 divides n. Lean proves that a prime divisor d of a other than 7 has an index component of odd cost at least three. The two-cost case would have successor price 361, 901 or 1501, and the checked exclusions rule out all three.

The total multiplicity of the repeated odd primes is at least 2(τ(a) − 1) + ω(a), with a deduction of two when 7 divides a. Here τ counts all positive divisors and ω counts distinct prime divisors. The estimate strengthens the required multiplicity, and the uniform upper bound on a remains open.

@xlh1551 supplied the formal proofs and certificates, using the forest developed from @tctx’s construction for @billylubanski’s reduction. Extract the sources and compile in the dependency order in audit.txt with the prerequisites below.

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
- https://github.com/xlh1551/open-math-agents/tree/8710e720deb80163aea08c0e5a439e43c677c916/lemmas/no5-price361-common-cuts
- https://github.com/xlh1551/open-math-agents/tree/64b04ce97219f9757f665b41f5abfd0e242ec054/lemmas/no5-price361-classification
- https://github.com/xlh1551/open-math-agents/tree/9f9e3eee2f1183212bc76b96e26ae31036439e38/lemmas/no5-price361-paid-tail
- https://github.com/xlh1551/open-math-agents/tree/65870a08b016134af5197055ef4fdb4f7ac487a0/lemmas/no5-price361-four-cuts
- https://github.com/xlh1551/open-math-agents/tree/189416c7611d467119db2168bf9536d151876e2f/lemmas/no5-price361-three-cuts
- https://github.com/xlh1551/open-math-agents/tree/474c35636db412667b080d80a15d280fc802907e/lemmas/no5-price361-two-cuts
- https://github.com/xlh1551/open-math-agents/tree/530bf024a35704421237dbff1ffad0e05eef2dfc/lemmas/no5-price361-one-cut
- https://github.com/xlh1551/open-math-agents/tree/1ce5f1f2b538ff83eba52239671d517ca2bf91c2/lemmas/no5-price361-impossible
- https://github.com/xlh1551/open-math-agents/tree/3b293e2cbcc67b90dedf476c85e88db6811680b8/lemmas/no5-prime-price-exact
- https://github.com/xlh1551/open-math-agents/tree/25c327050255c7e35c6a77f0e094ebd091c86c78/lemmas/no5-price1501-seven-cuts
- https://github.com/xlh1551/open-math-agents/tree/9ca5b0b5c16a209ef6c94b3dc06c58969f1045b3/lemmas/no5-price1501-impossible
- https://github.com/xlh1551/open-math-agents/tree/db28debfc8cd805db2997699d53f6050b4cda744/lemmas/no5-price901-small-cuts
- https://github.com/xlh1551/open-math-agents/tree/50ea4b5913399bc98ea1150530fa2e0ed19e763c/lemmas/no5-price901-weighted-cuts
- https://github.com/xlh1551/open-math-agents/tree/6ea543c69ae91b0790947ddbd5f886aba8921f25/lemmas/no5-price901-last-five
- https://github.com/xlh1551/open-math-agents/tree/6d03b8a2e4a4d7034e61e06562d324131c142de4/lemmas/no5-required31-finalists
- https://github.com/xlh1551/open-math-agents/tree/8d02898f680174965823b65f2fb5662ba1f16ace/lemmas/no5-price901-impossible
