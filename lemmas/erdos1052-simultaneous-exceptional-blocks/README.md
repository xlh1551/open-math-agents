# How many exceptional binary blocks can occur in one exponent?

Write a = v₂(n). Assume the hypotheses of FiveNoFive.Data in @billylubanski’s five-repeated-prime reduction of Erdős 1052, with a ≥ 25 and 13 dividing n. Call a prime divisor p > 7 of a exceptional when (2ᵖ + 1)/3 is composite and has at most one distinct prime divisor greater than one billion.

At most four exceptional indices divide any one a. If 7 divides a, at most two exceptional indices divide it. In the support containing 41, every exceptional index belongs to the set {2550853, 103443787, 166626487}. If the exponent of 11 in n is two, the sole possible exceptional index is 59494867. When in addition 7 divides a, every composite block at a prime index p > 7 dividing a contains at least two distinct prime divisors above one billion.

The previous list of seven candidates is the starting point. If several distinct prime indices divide a, their product divides a. For 11 products the certificate exhibits a divisor of two raised to that product plus one that conflicts with the unitary-perfect hypotheses. For example, 21823550143739 divides 2^(7 · 59494867) + 1 and is 2 modulo 3. An earlier theorem rules out such a divisor of 2ᵃ + 1. For several other products, the contradiction uses a short chain of factors of successive q + 1. Lean verifies the modular powers by repeated squaring, the required primality certificates, and the subset count across the seven candidates.

@xlh1551 supplied the product search, arithmetic certificates, and formal proofs. The record of the finite search is included in the archive. Only positive divisibility witnesses enter the proof. The absolute upper bound on a remains open.

Install the preceding packages, extract sources.tar.xz and compile the Lean files in the order in audit.txt.

[Earlier Fermat certificate and catalog prerequisites](https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627) · [Shared primality and multiplicative-order lemmas](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
