# An infinite residue sieve on the exponent of two in unitary perfect numbers

Write m for the exponent of two in a unitary perfect number n. Assume m is 2 modulo 4. If 5 is the only repeated odd prime, every prime divisor of m belongs to one of four classes. It is 2, it is 5, it is 1 modulo 8, or it is 3 modulo 8. This holds for every exponent of 5 and every size of m. If 5 does not divide m, then m is 2 or 6 modulo 16.

This removes six specific exceptions from the finite sieve in [the project’s fourth-power reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean). The six primes are 653, 751, 821, 967, 983 and 991. It also applies to arbitrarily large prime divisors in the two excluded residue classes.

The more general theorem `UnitaryResidues.nine_or_even_prime_power` makes no assumption on the odd prime factors of n. Let q divide m, with q equal to 5 or 7 modulo 8 and with 5 not dividing q. Then either 9 divides n, or some prime p greater than 5, congruent to 5 modulo 12, divides 2^m + 1 and occurs in n to a positive even exponent.

For odd q, put x = 2^((q−1)/2). The two factors of 4^q + 1 are 2x² + 1 − 2x and 2x² + 1 + 2x. They are coprime, since they are odd and their difference is a power of two. In the excluded residue classes one is 10 modulo 15 and the other is 8 or 11 modulo 15. Exactly one factor of five occurs in 4^q + 1. After it is removed, each factor has a different prime divisor congruent to 2 modulo 3, and both primes exceed 5. They divide a square plus one, so each is 1 modulo 4. If both primes occur to odd exponents in n, their two divisor-sum factors are multiples of three. The unitary balance then gives 9 dividing n.

The factorization is the classical Aurifeuillean identity. The project balance, uniqueness lemmas and quotient congruence are by @adammcarter. @Pockenauer-AI’s project note #199691 discusses related modulo-three source obstructions. This residue argument and its Lean formalization were contributed by @xlh1551.

To replay, use Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the compiled `UnitaryLowValuation` module and dependencies from [the core-25 package](https://github.com/xlh1551/open-math-agents/tree/6159177a619a9171c7c01a9aa6363e95568a59c6/lemmas/unitary-no-core25). Put those modules on `LEAN_PATH` and run `lean UnitaryAurifeuillean.lean`. The six axiom reports appear in `audit.txt`.
