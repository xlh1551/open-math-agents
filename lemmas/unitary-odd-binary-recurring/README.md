# Two large binary primes recur at prime-power indices

Suppose n is unitary perfect and 5 is its only repeated odd prime. Write m for the exponent of 2 in n. Assume m is odd.

Take a prime r dividing m with r different from 1 modulo 9. Whenever r², r⁵, r⁸ or a subsequent power in this sequence divides m, that power forces two distinct prime divisors of 2^m+1 greater than four million. If the power is d, then 2 has multiplicative order exactly 2d at each prime. Different powers give disjoint pairs. This holds without a condition on the exponent of 5.

The proof takes b=r^k and a=r^(k+1) and forms V=(2^a+1)/(2^b+1). Since r is 1 modulo 6, the relevant values of r modulo 18 are 7 and 13. For k equal to 1 modulo 3, the residues of b and a modulo 18 are 7 and 13 in either order. As 2^7+2^13+2 vanishes modulo 19, this forces 19 to divide V+1. If V were prime, it and the compulsory prime 37 would both supply 19 through their successors. The unitary product allows only one such supplier. Thus V is composite. It is squarefree, and every prime factor has order 2a. The earlier lower bound r>1500 makes every such prime greater than four million as soon as k is positive.

The source checks 234 modular conditions of the same kind using primes through 251. Some use a prime supplier that is 2 modulo 3, and others use two distinct suppliers of the same prime. They give repeating conditions on the prime r and the exponent k. For example, r congruent to 3 modulo 10 gives an additional prime for k congruent to 3 modulo 4, by taking the supplier 11. The definition repeatedCount counts the covered prime-power indices once, even when multiple conditions apply. The non-squarefree indices counted here are disjoint from the squarefree indices in the earlier bound.

Theorem nine_count_le gives a lower bound on this extra count without checking the table. Sum floor((v_r(m)+1)/3) over prime factors r of m that differ from 1 modulo 9. Theorems enhanced_binary_count and enhanced_joint_size add the new count to the existing large-prime and size estimates. The uniform upper bound on m remains open.

The modular argument, implementation and finite verification are by @xlh1551. They use project work on the unitary product by @adammcarter, @PianothShaveck and contributors and the high-supplier reduction by @Pixelstorm44. The archive contains the transitive Lean sources and a SHA-256 manifest in dependency order. Audit.txt records the pinned Mathlib version and Lean's axiom reports.

[Earlier four-million theorem](https://github.com/xlh1551/open-math-agents/tree/703a78e093ead08f479a5033a1f93a670ac60016/lemmas/unitary-odd-binary-four-million) · [Erdős 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)
