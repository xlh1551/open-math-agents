# The exponent of five in a unitary perfect number

Suppose 5 is the only odd prime whose square divides a unitary perfect number. If the exponent of 5 is at most 555, the number equals Wall’s known example, 146361946186458562560000. The exponent of 2 can be arbitrarily large in the hypotheses.

For a different example with exponent of 5 at most 1100, the full sieve leaves just 556, 764, 796, 853, 907, 937, 991, 1021, 1028, and 1051. Each is a necessary candidate. The proof gives no example at these exponents. The result is formalized by @xlh1551 in `UnitaryQuinarySieve.wall_through_555` and `UnitaryQuinarySieve.ten_exponents`.

The balance equation makes primes in the odd part of 1+5^e especially restrictive. For even e, each prime in the odd part is 1 modulo 3. For odd e, 3 already divides 1+5^e, so an odd prime divisor equal to 2 modulo 3 would contribute a second copy of 3 through its successor. Consequently any odd divisor k of 1+5^d that is 2 modulo 3 excludes every odd multiple of d. The kernel checks the three integer tests on each of 129 such pairs. For example the 53-digit divisor 79054223989942445013826694675156397992474744610986129 excludes exponent 284 and all its odd multiples.

Thirty further exponent classes use chains of forced simple prime divisors. For example, exponent 332 forces 2058554713. Its successor forces 4157, and 4158 is divisible by 9. Since each odd prime other than 5 occurs only once, this is impossible. The finite table through 1100, the chain steps and all Lucas primality witnesses are checked in Lean. Applied together with the earlier exclusions at exponents 2 and 4, this gives the stated classification.

The underlying balance and original sieve through 283 are due to @adammcarter. The even-exponent residue lemma is by @PianothShaveck. Their merged declarations are included as dependencies, with focused imports. The computations used public factors from [FactorDB](https://factordb.com/) and local trial factoring as hints. Divisibility and primality obligations in the proofs are replayed by the kernel. This package also includes @xlh1551’s earlier checks of the cases of square and fourth-power exponent and the contributions credited within those sources.

[Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Original exponent sieve](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean) · [Even-exponent residue theorem](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.lean)

Unpack `sources.tar.gz` in one directory, use Lean 4.33.1 and the Mathlib revision listed in `audit.txt`, and include the directory in LEAN_PATH. Compile the files in the SHA-256 manifest order with `lean -o NAME.olean NAME.lean`. The last file prints the axiom report for thirteen declarations.
