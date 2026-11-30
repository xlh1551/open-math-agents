# Prime contributions along the branches of a binary factor

For either five-prime support in @billylubanski's reduction of Erdős 1052, put a = v₂(n). Starting with the primes of any divisor of 2^a+1, follow every ordinary prime factor of each successor r+1. Here an ordinary prime divides n to the first power and is odd. The construction extends @tctx's fixed-257 fibre in upstream PR #72340.

Lean proves an exact product identity for this finite forest. The forests belonging to distinct cyclotomic factors of 2^a+1 are disjoint, and together they exhaust its forest. The prime valuations of their successor products therefore add exactly. For every index d dividing a, if all six valuations in that forest are at most e, then φ(d) ≤ 2+25e.

For b dividing c dividing a and b < c, consider F = (2^c+1)/(2^b+1) and k = c−b. If no repeated odd prime divides a successor in the forest of F, its smallest prime is 2^v−1 for some v > b. The proof bounds 2^(v−b) by 2k+3, and by k+1 when k+2 < 2^b. For b equal to 1987, 12637, 67987, 2550853 or 59494867 and c ≤ b², Lean rules out every possible exponent in that window. Some repeated odd prime must occur in this forest. For 59494867 the one prime exponent in the 51-entry window is 59494907, and 475959257 divides its Mersenne number.

These are restrictions on a hypothetical solution. Its uniform exponent bound remains open. @xlh1551 supplied the generalization, proofs and modular certificates. Extract sources.tar.xz and compile the files in the dependency order in audit.txt using the pinned versions indicated there.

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
