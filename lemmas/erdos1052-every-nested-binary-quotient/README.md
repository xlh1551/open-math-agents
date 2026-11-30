# Every quotient between nested binary indices uses a repeated odd prime

In either of the two five-prime supports from @billylubanski's reduction of Erdős 1052, write a for v₂(n). Let b divide c, c divide a and b < c. For b ≥ 3, some repeated odd prime divides a successor r+1 in the forest of (2^c+1)/(2^b+1). There is no bound on c in terms of b. For b = 1 the conclusion holds under the current target hypotheses a ≥ 25 and 13 dividing n.

To prove the first assertion, suppose that these successors contribute only powers of two to the six distinguished valuations. Then every ordinary prime r in the forest exceeds 2^b. Assign r weight 1/(r−1). For each nonterminal r, choose an ordinary child q dividing r+1. Each q has a unique parent, and its weight is at least twice the parent's. Thus the total weight is at most twice the weight of all terminal vertices. Every terminal prime is 2^v−1 with a different odd exponent v ≥ b+2. A geometric series bounds their total. The bound is strictly too small to meet the exact product identity.

The starting case uses a separate obstruction. A quotient supported only by powers of two would require every ordinary prime up to 2^c other than 3 to be in its forest. The previously checked forced prime 37 would then be present, and 37+1 already supplies the repeated prime 19.

For a prime p and j ≥ 1, the component at index p^(j+1) is exactly (2^(p^(j+1))+1)/(2^(p^j)+1). It therefore supplies an odd repeated prime even when its cyclotomic index is not squarefree. Distinct indices have disjoint forests. The number of disjoint indices known to require an odd contribution is at most the sum of the multiplicities of the five repeated odd primes in n.

@xlh1551 supplied the new proofs. The forest extends @tctx's fixed-257 construction in upstream PR #72340. These are verified partial results for the uniform upper bound on a. Extract sources.tar.xz and compile in the order listed in audit.txt.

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
