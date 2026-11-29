# Every starting prime forces a different smaller prime through five-exponent 2,101,250

Let n be unitary perfect with 5 its only repeated odd prime and 4 dividing m = v₂(n). Write e = v₅(n). If e ≤ 2,101,250 then each odd prime in (2ᵐ+1)(5ᵉ+1) forces a different smaller prime q of n outside both starting values, with q dividing the original prime plus one. All these q are 1 modulo 3. In particular 2|U|+2 ≤ m for the set U of starting primes.

The proof also rules out every prime of the form 2·5ᵃ−1 dividing 5ᵉ+1 for 1 ≤ a ≤ 1024, at **all** exponents e arising from the unitary assumptions. Since any such exception satisfies 2a² < e, the finite range in e follows. The upper endpoint is a proved range. Sharpness is open.

The checker evaluates an explicit witness for each candidate a. A proper divisor or a Fermat congruence can rule out primality. An odd period of 5 prevents a power from being −1 at an odd prime. For other entries, powering 5 to an odd exponent yields an element whose eighth or sixteenth power is −1. This constrains e to 8 modulo 16 or 16 modulo 32. In the first case 17 is forced and 3² divides 17+1. In the second case 29423041 is forced and 11 divides its successor. Then 3 divides 11+1, contradicting uniqueness of the prime that supplies 3 and is 17 modulo 24. The earlier collision proof covers 1249 and 31249 directly. All modular powers are checked by binary modular exponentiation with a Lean correctness proof. Every table block and the final matching theorem go through Lean’s kernel.

New proofs by @xlh1551 using @adammcarter’s unitary-product identities, the earlier companion construction in #221465, and the quadratic bound shared in note #245871. The registered upper bound on m remains open. [General exception count and collision proofs](https://github.com/xlh1551/open-math-agents/tree/469fd49fc7d1d11a83de3bb5b1ec37cd06d44fc9/lemmas/unitary-quinary-exception-bound) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FermatQuinaryTerminals
- FermatSmallFiveExponents
- FermatBothSeedMatching
- FermatExceptionCount
- FermatExceptionBound
- FermatFiveCollisionPrimes
- FermatFiveCollision
- FiveWeightCertificates
- FiveWeightSieve
- FiveWeightBlock1
- FiveWeightBlock33
- FiveWeightBlock65
- FiveWeightBlock97
- FiveWeightBlock129
- FiveWeightBlock161
- FiveWeightBlock193
- FiveWeightBlock225
- FiveWeightBlock257
- FiveWeightBlock289
- FiveWeightBlock321
- FiveWeightBlock353
- FiveWeightBlock385
- FiveWeightBlock417
- FiveWeightBlock449
- FiveWeightBlock481
- FiveWeightBlock513
- FiveWeightBlock545
- FiveWeightBlock577
- FiveWeightBlock609
- FiveWeightBlock641
- FiveWeightBlock673
- FiveWeightBlock705
- FiveWeightBlock737
- FiveWeightBlock769
- FiveWeightBlock801
- FiveWeightBlock833
- FiveWeightBlock865
- FiveWeightBlock897
- FiveWeightBlock929
- FiveWeightBlock961
- FiveWeightBlock993
- FiveWeightTo1024
- FiveWeightRangeAudit
