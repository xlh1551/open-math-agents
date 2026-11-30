# Joint restrictions on the prime factors of binary block successors

Assume the hypotheses of FiveNoFive.Data in @billylubanski’s five-repeated-prime reduction of Erdős 1052. Let a = v₂(n). For distinct primes p and r dividing a for which Rₚ = (2ᵖ + 1)/3 and Rᵣ = (2ʳ + 1)/3 are prime, gcd(Rₚ + 1, Rᵣ + 1) = 44. The proof uses the uniqueness of the source of each ordinary prime in the unitary divisor sum.

Suppose additionally that a ≥ 25 and 13 divides n. Fix any finite set I of eligible primes p. Among the prime divisors of all the numbers Rₚ + 1 for p in I, let P be the product of the distinct primes at most one billion other than 2 and 11. Let L be the product of all distinct primes above one billion. The small-prime list has the following simultaneous bounds.

| Repeated prime support | Maximum number of factors in P | Upper bound for P |
|---|---:|---:|
| 11, 17, 19, 41, 79 | 20 | strictly below 2⁵⁴⁸ |
| 11, 17, 19, 53, 79 | 22 | strictly below 2⁶⁰⁷ |

A list entry can occur only if certain other primes divide n. Within each group any two entries would require two different suppliers for the same ordinary prime. Lean checks the divisibility paths, the incompatibilities, and the product of the largest entries across the groups.

The exact relation is ∏(2^(p−2) + 1) = 33^|I| · P · L. Thus 2 raised to the sum of p−2 is strictly less than 33^|I| · 2ᴮ · L, with B equal to 548 or 607 as above. The small-prime factor 2ᴮ applies once to the whole collection, independently of how many prime indices it contains. The absolute upper bound on a remains open.

@xlh1551 supplied the certificates and formal proofs. Install the preceding sources and compile these Lean files in the order in audit.txt.

[Previous exponential bounds and prerequisites](https://github.com/xlh1551/open-math-agents/tree/22a6c31ae53adaef059b78fab2468343c73303e2/lemmas/erdos1052-large-successor-mass)
