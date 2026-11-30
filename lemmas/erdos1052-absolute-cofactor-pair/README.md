# Two distinct large prime divisors of a 48,348-digit cofactor

Let C = (2^160627 + 1)/(3 · 963763). There exist two distinct prime divisors of C exceeding one billion. In fact every prime divisor of C exceeds one billion. These are statements about this integer with no assumptions from Erdős 1052.

The previously checked Fermat witness proves C composite. If a prime r divides C, the order of 2 modulo r is 2 · 160627. The certificate rules out all 3112 possible values of r = 2 · 160627 · j + 1 below the cutoff and also handles 2 and 3. If C = rᵉ, this size bound and C < 2^160627 imply e ≤ 5538. For every prime k in that range, Lean checks adjacent integers whose kth powers strictly bracket C. Every other exponent in the table has a certified proper divisor. A prime divisor k of e would make C a kth power. Thus C is composite and is no power of a prime, so it has two distinct prime divisors. The GMP computation supplies the integer endpoints. Lean checks each inequality independently.

@xlh1551 supplied the calculation and proof. The standalone conclusion strengthens a conditional result from @billylubanski’s five-repeated-prime reduction. The general bound on the exponent of two remains open.

Install the preceding packages, extract sources.tar.xz and compile the Lean files in the order in audit.txt.

[Earlier Fermat certificate and catalog prerequisites](https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627) · [Shared primality and multiplicative-order lemmas](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
