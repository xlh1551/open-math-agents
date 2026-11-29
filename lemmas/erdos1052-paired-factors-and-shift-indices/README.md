# Prime factors in two companion blocks for Erdős 1052

Assume the five repeated odd primes have one of the two supports in @billylubanski’s reduction and the conditions of FiveNoFive.Data hold. Write a = v₂(n). Suppose p is a prime divisor of a and R = (2ᵖ + 1)/3 is prime. Earlier work gives p = 5u + 2. This package restricts the prime divisors of u and counts the prime factors forced by each divisor of u.

The only possible prime divisors of u below 4000 are 3469 and 3931. The proof excludes 1777 using the prime 1,337,465,109,571 dividing 2⁸⁸⁸⁵ + 1. Its successor forces 139 into n, which in turn forces 5. The new finite certificates cover 124 of the 126 primes congruent to 1 modulo 6 from 1987 through 3999. The first 102 came from local factor searches and the other 22 use explicit factors from FactorDB, with record IDs in evidence/fivefold-catalogue-supplement.json. Lean checks divisibility, any required primality, all successor chains, and coverage of the interval. The two surviving values are necessary candidates. Their occurrence remains open.

Since p ≤ 20000 already implies p = 7, any other p has either a prime shift u ≥ 4000 or p ≥ 60,169,807. The latter bound follows from squaring the least possible prime factor of a composite shift.

Suppose in addition that a ≥ 25 and 13 divides n. For every divisor d > 1 of u, consider the cyclotomic factors of 2ᵘ + 1 and 2⁵ᵘ + 1 for the orders d and 5d of −2. Across the two factors at most one ordinary prime can be at most one billion. Together with the earlier two-large-prime theorem this forces at least max(2, ω(block d) + ω(block(5d)) − 1) distinct primes above one billion, where ω counts distinct prime factors. The theorem sums these bounds across the disjoint orders and eligible roots. Each squarefree d > 1 also forces a prime above one billion congruent to 3 modulo 8, providing a further successor congruent to 2 modulo 3 from the repeated support.

@xlh1551 developed the paired count, closure certificates and Lean proofs. The absolute upper bound on a remains open. Compile the Lean sources in the order in audit.txt after the linked prerequisites. The evidence directory preserves discovery data.

[Previous proofs and prerequisites](https://github.com/xlh1551/open-math-agents/tree/68e9ebd06b6f54fdf8e128dfd98953e2670dfe10/lemmas/erdos1052-doubled-successor-families) · [FactorDB](https://factordb.com/)
