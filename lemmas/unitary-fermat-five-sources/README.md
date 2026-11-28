# Prime divisors forced by the Fermat core of a unitary perfect number

Suppose that n is unitary perfect and 5 is the only odd prime whose square divides n. Write m for the exponent of 2 in n, assume 4 divides m, and put r = v₂(m), F = 2^(2^r)+1 and D = 2^r−1. In the branch where F is prime, the following restrictions hold.

* Two different primes q and s divide n, with q ≡ 19 mod 120 and s ≡ 19 mod 60. Both q+1 and s+1 contribute an odd number of factors of 5 to the unitary-divisor product. Also 6q divides F+1 and q is at least max(61819, 36·minFac(r)+7), where minFac is the least prime factor.
* Every divisor d of D is 1 modulo 6. For each such d > 1, the number (2^d+1)/3 must be composite. In particular 5 cannot divide r. Otherwise d = 31 would be a divisor of D, and a Lucas certificate proves (2^31+1)/3 = 715827883 prime.
* F+1 is squarefree. For each prime ℓ dividing D there are two different prime divisors of 2^ℓ+1 at which 2 has multiplicative order exactly 2ℓ. At least one such prime is 19 modulo 120 and supplies an odd number of factors of 5 from its successor. These orders distinguish witnesses belonging to different ℓ. As a result, ω(D) ≤ v₅(n) and τ(D) + ω(D) ≤ ω(2^D+1), where τ counts positive divisors and ω counts distinct prime factors.

The proof tracks factors in the identity for the sum of unitary divisors. The unique source of 3 restricts the residue classes of the remaining primes. Counting factors of 5 then forces a second source. For the numerical bound, the 515 integers 120k+19 for 0 ≤ k < 515 have explicit certificates. Each gives either a proper factor or a modular-order obstruction. The computation uses binary modular exponentiation, with its correctness theorem and all 43 batches checked in Lean. The size bound leaves the existence of larger candidates open. The project's uniform upper bound on m remains open.

Lean proofs by @xlh1551, using @adammcarter’s merged unitary-product identity and prime-source results. @jaredwilder’s pure-power blind pairs and exact binary orders prompted the analysis of the Fermat core. Earlier project notes #219152 and #221465 contain the precursor order bounds and the first companion result.

For reproduction use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory and Mathlib’s paths from `lake env printenv LEAN_PATH` to LEAN_PATH. Compile each file with `lean -o NAME.olean NAME.lean` in the following order. The last file prints the axiom report for every new public theorem. Source SHA-256 values and the resulting reports are in `audit.txt`.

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
- EvenFivePairedSources
- EvenFiveSourceIndex
- EvenFiveMersenneRestriction
- EvenFiveSuccessorFactors
- EvenFiveSecondGeneration
- EvenFiveCheckData
- EvenFiveSourceCertificate
- EvenFiveCheck000
- EvenFiveCheck012
- EvenFiveCheck024
- EvenFiveCheck036
- EvenFiveCheck048
- EvenFiveCheck060
- EvenFiveCheck072
- EvenFiveCheck084
- EvenFiveCheck096
- EvenFiveCheck108
- EvenFiveCheck120
- EvenFiveCheck132
- EvenFiveCheck144
- EvenFiveCheck156
- EvenFiveCheck168
- EvenFiveCheck180
- EvenFiveCheck192
- EvenFiveCheck204
- EvenFiveCheck216
- EvenFiveCheck228
- EvenFiveCheck240
- EvenFiveCheck252
- EvenFiveCheck264
- EvenFiveCheck276
- EvenFiveCheck288
- EvenFiveCheck300
- EvenFiveCheck312
- EvenFiveCheck324
- EvenFiveCheck336
- EvenFiveCheck348
- EvenFiveCheck360
- EvenFiveCheck372
- EvenFiveCheck384
- EvenFiveCheck396
- EvenFiveCheck408
- EvenFiveCheck420
- EvenFiveCheck432
- EvenFiveCheck444
- EvenFiveCheck456
- EvenFiveCheck468
- EvenFiveCheck480
- EvenFiveCheck492
- EvenFiveCheck504
- EvenFiveSourceTable
- EvenFiveSourceCutoff
- EvenFiveLargeSource
- EvenFiveSuccessorBudget
- EvenFiveExponentBudget
- EvenFiveSourcesAudit
