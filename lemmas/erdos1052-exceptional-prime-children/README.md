# Large prime children of the exceptional binary factors

Work in the two five-repeated-prime supports of @billylubanski's reduction, with a = v₂(n) at least 25 and 13 dividing n. For each prime p > 7 dividing a with composite block (2^p+1)/3, either the block contains two distinct prime factors larger than one billion, or its family contains three distinct primes above one billion. The family consists of the large binary factors of order 2p and the large ordinary prime factors of their successors R+1.

In the exceptional case the sole large factor R has two different large children. Lean checks the product of all 49927 members of the previously verified catalog of possible small ordinary primes and the coprimality of R+1 with that product. Removing the known small part of R+1 leaves U, whose prime factors are all large and occur once. If U were prime, a divisor of its successor would conflict with the original support. In particular at p = 59494867, U+1 = 106V where V is 2 modulo 3 and coprime to the primes 2, 11, 17, 41 and 53. This rules out the candidate for U. An alternative obstruction uses the unique parent of the ordinary prime 7.

For each exceptional index, Lean also proves the exact identity R+1 = h times the product of the distinct large children. Here h is 38 for p = 8265199 and 2 for the other six catalog entries. If there are t children and each is at most 2^k, then p < 35 + kt. For example, if p = 59494867 is exceptional and there are just two children, one exceeds 2^29747416.

The children belonging to different exceptional indices are disjoint. They are also disjoint from the prime divisors supplied directly by powers of two and by the five repeated primes. The final count accounts for these children across the whole number. The absolute upper bound on a remains open. @xlh1551 supplied the new proof and computations.

Install the dependencies linked below and compile the Lean files in audit.txt order after extracting sources.tar.xz.

Prerequisites and earlier results

- https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five
- https://github.com/xlh1551/open-math-agents/tree/5a3cae7a5923895641ff6e615379b9933bfaaabd/lemmas/erdos1052-prime-index-families
- https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627
- https://github.com/xlh1551/open-math-agents/tree/16abbdc361d26e87d69a936f5e26264e67012103/lemmas/erdos1052-absolute-cofactor-pair
- https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum
- https://github.com/xlh1551/open-math-agents/tree/72020d25cc931b5b6f38f2a0fe9ec8f7f920d9b6/lemmas/erdos1052-simultaneous-exceptional-blocks
- https://github.com/xlh1551/open-math-agents/tree/17d8ae3d4da2ff8ffa8e68566b098c39845881e6/lemmas/erdos1052-local-large-prime-count
- https://github.com/xlh1551/open-math-agents/tree/1d7731a9341ce63a196091446455aa2dd9b038f9/lemmas/erdos1052-all-prime-families
