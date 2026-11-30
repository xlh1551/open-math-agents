# A factor count for every subexponent in the five-repeated-prime case

Let a = v₂(n) and let b divide a. Assume FiveNoFive.Data for @billylubanski’s two five-repeated-prime supports, with a ≥ 25 and 13 dividing n. Let L(b) count the distinct primes above one billion in 2ᵇ + 1. Put H(b) equal to the number of positive divisors of b other than 1 and 7. Let W(b) be the sum of vₚ(b)vᵣ(b) over unordered pairs of distinct primes p,r dividing b that are both 3 modulo 4.

For each prime p > 7 dividing b with composite (2ᵖ + 1)/3, add one to H(b) + W(b). The resulting sum is at most L(b) + 4. When 7 divides a, it is at most L(b) + 2. The exact version removes from the sum just the exceptional indices actually present.

In the branch where v₁₁(n) = 2 this becomes a bound computed entirely from the factorization of b. Let P(b) count all prime divisors of b above 7. Then

    L(b) ≥ H(b) + W(b) + P(b) − ε,

where ε = 1 if 59494867 divides b and 7 does not divide a, and ε = 0 otherwise. For the support containing 41 a second computable version counts the prime divisors p > 7 of b for which either 5 does not divide p−2 or 25 divides p−2. This version loses at most one.

The proof separates factors by the multiplicative order of 2 modulo each prime. Every eligible divisor d gives an order 2d represented inside 2ᵇ + 1 itself. Additional factors at prime indices and at products of powers of two distinct prime bases lie in disjoint sets of orders. A criterion for prime cyclotomic values in earlier work implies that all relevant prime-index blocks are composite in the low-11 branch. The simultaneous exception bounds account for the losses. This gives lower bounds on distinct large factors. The absolute upper bound on a remains open.

@xlh1551 supplied the counting proofs and their computational prerequisites.

Install the preceding packages, extract sources.tar.xz and compile the Lean files in the order in audit.txt.

[Earlier Fermat certificate and catalog prerequisites](https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627) · [Shared primality and multiplicative-order lemmas](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)

[Simultaneous exception bounds](https://github.com/xlh1551/open-math-agents/tree/72020d25cc931b5b6f38f2a0fe9ec8f7f920d9b6/lemmas/erdos1052-simultaneous-exceptional-blocks)

[Binary factor spectrum and power pairs](https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum)
