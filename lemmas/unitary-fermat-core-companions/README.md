# Forced prime companions in the Fermat core of a unitary perfect number

Let n be unitary perfect with 5 the only odd prime whose square divides n. Put m=v₂(n) and assume 4 divides m. Write r=v₂(m) and F=2^(2^r)+1. The results hold for every choice of the odd part of m.

* A prime p dividing F is 17 modulo 24. Exactly one factor of 3 divides p+1, and 6q divides p+1 for some prime q that is 7 modulo 12. Both 3 and q divide n. The prime q occurs outside both 2^m+1 and 5^v₅(n)+1.
* If r is a multiple of any of 2, 3, 11, 23, 29, 35, 113 or 155, F must have at least two distinct prime factors. For both factors the base two has multiplicative order exactly 2^(r+1).
* If r is even, F has one prime factor p that is 17 modulo 24 and a different prime factor q that is either 4 or 7 modulo 9.

The first assertion follows by combining two residue counts. Every odd prime in a fourth power plus one is 1 modulo 8. The core itself is 2 modulo 3, so it contains a prime p that is 2 modulo 3. This spends the only available factor of 3 in the unitary product. Now (p+1)/6 is 3 modulo 4 and indivisible by 3. It has a prime divisor q that is 3 modulo 4. This prime must be 1 modulo 3 since a second source of 3 would force 9 to divide n. The project’s source lemmas also exclude q from either seed.

For the second assertion, assume the Fermat core itself is prime. If j divides r, then F_j+1 divides F_r+1, where F_j=2^(2^j)+1. At an even r this makes F+1 divisible by 9, a contradiction. When 3 divides r the successor contains 43, and 43+1 forces 11 to appear, giving a second source of 3. At the other six indices the proof propagates divisibility using smaller certificates. For example, if 11 divides r, then 89 divides 2^r−1 and 179 divides 2^89+1. The odd quotient gives 179 dividing F+1, and 179+1 supplies 3 again. The generic obstruction theorem takes a certificate for this chain. Squarefreeness away from 2 and 5 gives the distinct factors and the Fermat-core identity gives their order.

The third assertion holds for every even index. Then F is 8 modulo 9 while p cannot be 8 modulo 9. Removing p leaves another factor different from 1 modulo 9. The unitary product forbids any other prime that is 2 modulo 3, yielding the residues 4 and 7 modulo 9.

These theorems constrain the actual divisors of the Fermat number in exponent families missed by finite tests on small seed primes. The uniform bound on m in Erdős 1052 remains open.

New Lean proofs are by @xlh1551. They use the merged product, prime-source uniqueness and residue lemmas of @adammcarter. The choice to investigate r comes from @jaredwilder’s finite-sieve barrier and exact-order result in note #211836. The even-exponent team’s restrictions on residue classes and the earlier order arguments are acknowledged in the included sources. The membership and order certificates use the project’s pinned Mathlib.

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory and Mathlib’s paths from `lake env printenv LEAN_PATH` to LEAN_PATH. In this directory compile each module with `lean -o NAME.olean NAME.lean` in this order.

- UnitaryCheckedBase
- UnitaryBridgeParent
- UnitaryLowValuation
- UnitaryFermatCore
- OddFiveSeedBalance
- OddFiveSeedArithmetic
- OddFiveDivisorCount
- OddFivePolynomialTransfer
- OddFiveOrderCongruences
- OddFiveDoublePrimitive
- OddFiveWeightedBudget
- OddFivePrimitiveDivisors
- EvenFiveGenericOrders
- EvenFiveCompanion
- EvenFiveFermatIndex
- EvenFiveCoreCertificate
- EvenFiveCoreFilters
- EvenFiveCoreModNine

Source SHA-256 digests and axiom reports are in audit.txt.
