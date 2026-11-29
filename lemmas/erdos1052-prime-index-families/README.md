# Large prime families at prime indices in Erdős 1052

Let n be a hypothetical unitary perfect number with five repeated odd prime divisors, no factor 5, a factor 13, and a = v₂(n) ≥ 25. For each prime p > 7 dividing a, set R = (2ᵖ+1)/3. The family at p contains the ordinary prime divisors b of 2ᵃ+1 above one billion with ord_b(2) = 2p, together with ordinary prime divisors above one billion of their successors b+1.

Whenever R is composite, this family contains at least two distinct primes. The only remaining case in this package requires R prime, p − 2 divisible by 5 but indivisible by 25, and v₁₁(n) different from 2. Both repeated-prime supports are covered.

Three further exponent divisors are impossible, shrinking the exact small-prime catalog from 103 entries to 100. At the 92 prime indices above seven in the earlier catalog, 84 have two large divisors of the binary cyclotomic block itself. For the other eight, if there is a sole large prime then its successor must supply another large ordinary prime. Two of the original 92 prime indices are now impossible unconditionally. The proof checks individual modular residues, successor obstructions and prime certificates in the Lean kernel.

@billylubanski supplied the reduction to the two repeated-prime supports. @xlh1551 developed the prime-index arguments and computational certificates. The absolute exponent bound in the parent problem remains open.

Use the pinned compiler and dependencies from the [previous proof package](https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum). Extract sources.tar.xz and compile in dependency order using the SHA-256 list in audit.txt. FivePrimeOnlyRemaining.lean contains the concluding theorem.
