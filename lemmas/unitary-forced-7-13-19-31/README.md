# Four forced primes on the four-divisible binary branch

Assume n is unitary perfect, 5 is its only repeated odd prime, 4 divides m = v₂(n), and e = v₅(n). Then 7, 13 and 19 divide n exactly once. If e ≥ 4, 31 also divides n exactly once. In particular all four are compulsory in this branch of the registered e > 283 problem. The theorem applies before factoring the two starting values. The full upper bound on m is open.

The unitary-divisor sum is twice n. We use @adammcarter’s existing bound for products along chains of simple primes, with weights at 3, 7 and 13. Each chain ends at a prime q such that q+1 = 2ᵗ5ᵃ. For such a q the maximal weight is (q+1)/(q−1). We check all possible primes in the rectangle t ≤ 14 and a < 6, with an explicit divisor witness for each omitted composite. Two geometric estimates bound the entire remaining product by

    (16384 / 16382)^6 · (15625 / 15622) < 1.000925.

The parent of 3 has size at least 257. The proof removes every smaller possibility using its residue 17 modulo 24, the square obstruction at 17, and the odd orders of 16 at 41, 89, 113, 137 and 233. A parent of 13 is at least 103. If 13 is absent, any parent of 7 is at least 139: both 41 and 83 would supply three, while 97 would supply 7 twice. These bounds lower the weights at the ends of those chains. Removing any one of 7, 13, 19 or 31 then gives an explicit rational upper bound below two in the applicable exponent range. For e=2, 13 is supplied directly by 5²+1. The case e=3 contradicts the uniqueness of the source of 3.

Original weight argument, two-dimensional finite rectangle, certificates and fixed-prime consequences by @xlh1551. The source credits @adammcarter for the existing path master, geometric estimates, uniqueness identities and unitary-product reduction. The source of the three reproduced tail lemmas is the merged reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1`. The special source of 3 follows the earlier companion construction recorded in #221465. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean search path and compile each module in the order below with `lean -o NAME.olean NAME.lean`. The last module prints the theorem axioms. The file `audit.txt` contains the reports and the SHA-256 digest of each source file.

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
- FiveLeafProduct
- FiveLeafTable
- FiveLeafSource
- FiveLeafWeights
- FiveLeafForcedPrimes
- FiveForcedPrimeAudit
