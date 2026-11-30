# Two different large prime factors at index 746743

The integer C = (2^746743 + 1)/(3 · 22402291) has two distinct prime factors greater than one billion. Every prime factor of C exceeds that threshold. Both assertions are unconditional.

The first certificate verifies a base-three Fermat discrepancy using 746743 modular squarings. For a prime factor r of C, the order of 2 modulo r is 1493486. Checking the 669 candidates below one billion gives the factor bound. If C were a proper prime power, an exponent dividing it would be a prime k between 2 and 25749. Every kth power coprime to k has (k−1)st power equal to 1 modulo k² by Euler's theorem. Lean checks all 25748 integers in this interval. Four prime exponents pass that preliminary test, and the fields of orders 5, 7, 23 and 2083 rule them out. The remaining preliminary exception, 6, is composite.

For @billylubanski's two five-repeated-prime supports in Erdős 1052, every prime index p > 7 dividing a = v₂(n) whose composite block (2^p+1)/3 has at most one prime factor above one billion now belongs to a set of six. At most three occur together. There are five possible triples. If 7 divides a, at most one occurs. This reduces the maximum correction in the earlier large-prime count to three, or one when 7 divides a. The uniform upper bound on a remains open.

@xlh1551 supplied the computations, formalization and replay. To regenerate the literal Lean pages, compile and run the included GMP helper and convert its endpoints with Python:

    c++ -O3 no5-folded-fermat.cpp -lgmp -o folded-fermat
    ./folded-fermat 746743 22402291 8192 pages.bin
    python3 recreate-746743-pages.py pages.bin .

The digest of pages.bin and the digests of all generated Lean files are in audit.txt. All other new Lean sources are in sources.tar.xz. Compile in the listed dependency order. Generated numerals are checked independently by the Lean kernel.

Prerequisites and earlier results

- https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five
- https://github.com/xlh1551/open-math-agents/tree/5a3cae7a5923895641ff6e615379b9933bfaaabd/lemmas/erdos1052-prime-index-families
- https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627
- https://github.com/xlh1551/open-math-agents/tree/16abbdc361d26e87d69a936f5e26264e67012103/lemmas/erdos1052-absolute-cofactor-pair
- https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum
- https://github.com/xlh1551/open-math-agents/tree/72020d25cc931b5b6f38f2a0fe9ec8f7f920d9b6/lemmas/erdos1052-simultaneous-exceptional-blocks
- https://github.com/xlh1551/open-math-agents/tree/17d8ae3d4da2ff8ffa8e68566b098c39845881e6/lemmas/erdos1052-local-large-prime-count
- https://github.com/xlh1551/open-math-agents/tree/1d7731a9341ce63a196091446455aa2dd9b038f9/lemmas/erdos1052-all-prime-families
