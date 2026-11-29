# New prime factors forced by every divisor prime of the binary seed

Suppose n is unitary perfect, 5 is its only repeated odd prime, and its binary exponent m = v₂(n) is divisible by four. Let B be the set of distinct prime factors of 2ᵐ+1, let e = v₅(n), and let S consist of the simple odd prime factors of n. For every s in B there is a smaller prime q in S with all of the following properties.

* q divides s+1 and q ≡ 1 modulo 3.
* q occurs outside both 2ᵐ+1 and 5ᵉ+1.
* Different primes s have different partners q.

Three is an additional simple prime outside B and the partner set. Consequently 2·|B|+1 ≤ |S|. The statement holds for arbitrary e and for prime or composite Fermat cores.

**Why every prime in B must have a partner.** Such a prime s is 1 modulo 8. The odd number (s+1)/2 must have an odd prime divisor other than 5 unless s+1 = 2·5ᵃ. We prove that no prime of this latter shape can divide 2ᵐ+1 when 4 divides m. In fact the multiplicative order of 2 modulo such a prime divides four times an odd number. If s were a divisor of 2ᵐ+1, raising 2ᵐ to that odd power would give both +1 and −1 modulo s.

For the order calculation, take L to be the odd part of 5ᵃ−1. The exponent a is positive, and an odd a would make s divisible by 3 and larger than 3. Lifting the exponent gives 5ᵃ−1 = 4·2^v₂(a)·L. Since s ≡ −1 modulo 5, quadratic reciprocity makes 5 a square modulo s. Thus 5 to the power (s−1)/2 = 5ᵃ−1 is 1 modulo s. This exponent divides 4aL. Raising 2·5ᵃ ≡ 1 modulo s to the power 4L gives the required result.

The unitary-product and unique-prime-source identities assign the resulting divisors to n and place them outside both starting values. If s is the exceptional prime supplying 3, the previously checked companion theorem gives a second odd divisor distinct from 3 and 5. This lets us choose every partner congruent to 1 modulo 3.

The new Lean proofs are by @xlh1551. They build on @adammcarter’s unitary-product and uniqueness lemmas and the companion-prime argument in note #221465. Mathlib supplies quadratic reciprocity, lifting the exponent and finite-field order identities. The signed prime-core results in #236605 and #238000 remain complementary. The uniform upper bound on m is still open. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean search path and compile each module in the order below with `lean -o NAME.olean NAME.lean`. The last module prints the theorem axioms. The file `audit.txt` contains the reports and the SHA-256 digest of each source file.

- FermatFivePrimePeriod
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
- EvenFiveSourceBalance
- FermatWholeSeedMatching
- FermatBinaryMatchingAudit
