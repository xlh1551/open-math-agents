# Large prime factors carry almost all of the size of a prime block successor

Under @billylubanski’s reduction for Erdős 1052, suppose the candidate unitary perfect number n has 13 as a divisor, exponent a = v₂(n) ≥ 25, and one of the two five-prime repeated supports with 5 absent, subject to FiveNoFive.Data. Take a prime p dividing a with R = (2ᵖ+1)/3 prime and write u = (p−2)/5.

Let P be the product of the distinct prime divisors of R+1 at most one billion other than 2 and 11. Let L be the product of all distinct prime divisors above one billion. Then R+1 = 44 P L exactly. In the support containing 41, P² ≤ rad(u)³. In the support containing 53, P² ≤ 5 rad(u)³. Here rad(u) is the product of the distinct prime divisors of u.

Each prime contributing to P has a different prime index d dividing u. The previously verified lookup gives q² ≤ d³ for every allowable pair on the 41 support. On the 53 support the only exception is q = 191751361, where q² ≤ 5d³. Each loss is charged at most once. The exact factorization follows from squarefreeness of 2⁵ᵘ+1 and 3(R+1) = 4(2⁵ᵘ+1).

For p other than 7, the prior index gap guarantees u ≥ 4000. The verified bound 33 P < 2^⌊u/128⌋ gives

    L > 2^(5u − ⌊u/128⌋).

For any finite collection of such eligible indices p in the same n, these large-prime sets are pairwise disjoint. Their combined product divides n and is at least 2 raised to the sum of the displayed exponents. The argument uses uniqueness of the source of each ordinary prime in the unitary divisor sum.

@xlh1551 supplied the product bounds and formal proofs. The absolute upper bound on a remains open. The four Lean files compile in the order in audit.txt after installing the previous verified sources.

[Previous small-prime inventory and prerequisites](https://github.com/xlh1551/open-math-agents/tree/94171ef887f94d374633f4c98ae69bc3789e4bc3/lemmas/erdos1052-small-successor-inventory)
