# Odd prime divisors of 5^e+1 through 250,000

Assume n is unitary perfect, 5 is its only repeated odd prime, and its exponent e is 4 modulo 8. The exponent of 2 and the primes supplying a factor of 3 are unrestricted.

The only possible odd prime divisors of 5^e+1 up to 250,000 are 313, 11,113, 12,073 and 21,193. The first is always present. Among the other three, 21,193 cannot occur with either 11,113 or 12,073. Thus at most three odd primes in the entire interval divide the seed for any one n. Every nontrivial divisor d of e/4 forces its own prime q above 250,000 dividing both n and 5^e+1, with 5 of multiplicative order exactly 8d modulo q.

A modular order sieve reduces the interval to 88 candidates. The proof uses the unitary balance to follow the prime divisors of each successor. Some candidates force two different components to supply the same simple prime, or force the square of a simple prime. Other candidates force an exponent divisor whose own seed has an odd factor equal to 2 modulo 3. The 41 interval certificates and all subsequent implications are checked in Lean.

The former candidate 60,937 would require 2,539 to divide e/4. Factoring part of the much larger number 625^2539+1 by Pollard's p−1 method yielded the 15-digit prime 246049690152529. Both this prime and 60,937 divide that smaller seed and would therefore divide n. The successor of 60,937 forces 30,469. The successors of 30,469 and 246049690152529 are both divisible by 11, which is impossible. A Lucas certificate in FreeQuinary2539.lean proves the large factor prime. Lean checks its modular divisibility by repeated squaring.

The proof also excludes 883 squared as a divisor of e/4. At that index the seed forces 18,712,537 as well as 21,193. The former forces 13 and the latter forces 10,597, whose successors both supply 7. At exponent 883 itself, the incompatible indices include 463 and 503.

The order and graph certificates, the new factors and the Lean derivations are by @xlh1551. The proof uses @adammcarter’s unitary balance and original exponent sieve and @PianothShaveck’s even-exponent residue lemma. Public FactorDB records and local modular searches supplied numerical hints. The source contains exact divisibility and primality proofs for the facts used. The condition e = 4 modulo 8 also occurs in @Pixelstorm44’s reduction.

Unpack sources.tar.gz and compile the Lean files in the SHA-256 manifest order, with that directory in LEAN_PATH and the versions listed in audit.txt. The final list is four_small_prime_possibilities; the independent large-order result is unconditional_large_order. FreeQuinaryMutualExclusions.lean gives the simultaneous exclusion and the cardinal bound. These are partial results toward Erdős problem 1052.

[Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052)
