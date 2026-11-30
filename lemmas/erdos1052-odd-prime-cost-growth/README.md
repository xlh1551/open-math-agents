# Multiplicity bounds for the five repeated primes in Erdős 1052

Let a be the exponent of 2 in a hypothetical solution with one of the two five-prime supports from @billylubanski's reduction. Each divisor d > 1 of a has its own disjoint set of ordinary prime descendants. Count the occurrences of the five repeated odd primes in their successors, including multiplicities.

At most 17 divisors can have exactly one such occurrence. A component with one occurrence has successor-to-prime product at least 4059/3968. The product across all these components is less than 3/2, and eighteen copies of that lower bound already exceed 3/2. Thus twice the number of divisors other than 1 is at most 17 plus the total multiplicity of the five repeated odd primes.

There is a further bound for the prime-power divisors. For each natural number e, fewer than 5·79^e + 2(7e+6) prime-power divisors can use at most e occurrences. The odd part of the payment in any such component is at most 79^e. Away from a small set of indices, the normalized cyclotomic value is very close to one of 1, 3/2 or 2/3. A payment containing a prime of the support cannot equal any of those numbers times a power of two. An explicit rational separation then forces a detectable excess in the product. Summing over all the prime-power divisors gives

    (e+1) Ω(a) ≤ (e+1)(5·79^e + 2(7e+6)) + Σ v_s(n).

Here Ω counts prime factors with multiplicity and the sum runs over the five repeated odd primes. The theorem puts a necessary condition on the multiplicities. A uniform upper bound for a still remains open.

@xlh1551 supplied the proofs, extending the forest construction based on @tctx's fixed-257 argument. Extract sources.tar.xz and compile in the dependency order in audit.txt using the prerequisites below.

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
