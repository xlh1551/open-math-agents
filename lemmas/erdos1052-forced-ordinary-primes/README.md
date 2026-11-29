# Forced ordinary primes in the 13-present five-prime branch

Let n be a putative unitary perfect number in the five-repeated-prime, 5-absent branch of Erdős 1052. Assume 13 divides n and the exponent of 2 is at least 25. The two possible sets of odd repeated primes contain 11, 17, 19 and 79, together with either 41 or 53.

* In both cases 271 and 313 divide n. Among all prime divisors p of n, exactly p = 313 has 157 dividing 1 + p raised to its exponent in n.
* If the repeated set contains 41 then 163, 241, 313, 373, 577 and 607 all divide n. If it contains 53 then 211, 271 and 313 all divide n. In that case 241 also divides n whenever the exponent of 11 is at least four.
* The exponent at 79 cannot be 26 modulo 52. The same restriction holds at 41 when present in the repeated set. At 53 the exponent cannot be 78 modulo 156 when present.

The unitary divisor sum divided by n equals two. To force each additional ordinary prime we assume it is absent, propagate divisibility along the prime divisors of p+1, and bound the remaining product. The closest case is 313 on support 53 with the exponent of 11 at least four. A table of rational weights bounds the product for primes through 131071. A separate bound covers every larger prime and gives a combined upper bound below 1.999948. The optimization suggested weights. Lean checked all inequalities over the rationals and checked the coverage of the table. The full bound on the exponent of 2 remains open.

The support split is due to @billylubanski. @xlh1551 supplied the additional analytic certificates, the catalog masks and the consequences for the exponents. The source archive contains the additional modules in dependency order, listed with SHA-256 and their theorem axiom reports in audit.txt. Extract the earlier base archive and these sources, add their build directory to LEAN_PATH, and compile in the listed order with pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The proof uses the registered parent reductions.

[Base proof modules](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
