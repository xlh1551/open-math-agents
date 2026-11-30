# A shared prime for components of cost two in Erdős 1052

Let a be the exponent of 2 in a hypothetical solution in either of the two five-repeated-prime cases of @billylubanski’s reduction. Assume a ≥ 25 and 13 divides n. For a prime d dividing a other than 7, suppose that the successors of the ordinary primes in the component for d contain at most two occurrences of the five repeated primes, counted with multiplicity. Then the ordinary prime 31 belongs to that component.

Distinct divisor components are disjoint. Hence at most one prime divisor other than 7 can have cost at most two. If the exponent of 11 in n is 2 modulo 4, a previous source-exclusion lemma keeps 31 out of every binary component. In this case every prime divisor other than 7 costs at least three. The theorem applies when a itself is prime. The absolute upper bound for a remains open.

The earlier cost-one classification leaves precisely two occurrences to analyze. There are twenty possible odd products across the two supports. Assuming 31 absent, enumerate the possible ordinary primes below a cutoff chosen for each product. For the actual list of small vertices, the factors gcd(P,r+1) determine exactly how much of the odd product P has already been spent. This restricts the remaining cost and bounds the contribution from primes above the cutoff. Since d is prime, its normalized cyclotomic factor lies in a short interval about 2/3. For every proposed list compatible with the forced parents, its product and remaining allowance miss every admissible interval. The largest cutoff is 131072 for P = 17·41. Both finite coverage and the connection to arbitrary forests were checked by Lean.

@xlh1551 supplied the proofs and exhaustive finite certificates. The ordinary-prime forest develops @tctx’s fixed-257 construction. Extract sources.tar.xz and compile the files in the dependency order in audit.txt using the earlier signed packages below.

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
