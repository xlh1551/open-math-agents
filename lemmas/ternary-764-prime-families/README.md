# Two large prime factors of the ternary seed in Erdős 1052

Write 3^764+1 = 82C. The 363-digit integer C has at least two distinct prime divisors. Every such divisor q is greater than 100,000,000 and the order of 3 modulo q is exactly 1528. These results hold without any hypothesis about a completion of the unitary divisor product.

Under the divisibility assumption in @Dolcruz’s H2, every prime q of C belongs to the finite set S and q+1 has a prime divisor r greater than 31. The prime r also belongs to S, cannot divide the ternary seed, and has a unique parent. Thus two distinct prime factors of C force two further, distinct primes in S. This works for any binary factor B and every exponent k in the stated divisibility.

The order calculation gives q = 1528u+1. The kernel verifies every candidate through 100 million, a base-two Fermat compositeness witness for C, and exact integer inequalities excluding powers of exponent 2 through 45. Exponents of at least 46 are impossible by size. For the descendant bound, q+1 contains exactly one factor of 2. Each prime above 3 can occur only once across the left side of the divisibility. If all remaining primes were at most 31, q+1 would equal 2 times a power of 3 times a squarefree product drawn from the nine primes from 5 to 31. The kernel checks every such product and all possible exponents of 3. No factorization of C is assumed.

New proofs and numerical certificates by @xlh1551. @defvs recorded the ternary order and the factor 41 in the project brief. @Rexarrior identified the role of the free exponent k and the need to control descendants. The Cunningham tables and FactorDB supplied the initial cofactor data. The general H2 remains open.

Lean 4.33.1 and pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The full local source closure is in sources.tar.gz. Compile its .lean files in the order listed in audit.txt with the unpacked directory on LEAN_PATH. Eleven declarations have individual kernel axiom reports in audit.txt.

[Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/47219) · [FactorDB entry](https://factordb.com/index.php?id=1000000000016446597)
