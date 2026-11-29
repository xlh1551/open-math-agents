# A finite sieve for the exponent of two in Erdős 1052

Let n be unitary perfect, with 5 its only repeated odd prime. Write m for the exponent of two and e for the exponent of five. Assume m and e are at least 16 and e is 2 modulo 4.

The exponent m is 2 modulo 4 and is divisible by none of a specified list of 785 distinct odd primes. Let P be four times their product. Then gcd(P,m) = 2. In every interval of P consecutive integers, strictly fewer than 5.37% of the integers satisfy that necessary condition. For example, if 7 divides m, then 29 divides the binary seed, contrary to its allowed prime residues. Each of the 784 table entries records an excluded exponent divisor and a witnessing seed prime. The additional exclusion of 3 uses the prime 13 in both starting factors. The exact inequality follows by Euler’s totient formula, using 25 blocks of kernel-checked arithmetic. The bound measures the fraction of exponents permitted by the sieve. It leaves open whether any of those exponents occur.

A different argument constructs arbitrarily long blocks of excluded values in every progression compatible with m = 2 modulo 4. The blocking divisors can avoid any specified set of small factors. A common obstruction works for both m and e. Dirichlet’s theorem supplies primes p congruent to 77 modulo 120 and to minus one modulo all other small primes. Both 2 and 5 are quadratic nonresidues modulo p. Therefore d = (p − 1)/4 cannot divide either exponent, and d has no prescribed small factor. Finally, each divisor d > 1 of m/2 or e/2 forces a prime of the corresponding starting factor whose multiplicative order for that base is 4d and whose size is at least 12d+1.

The sieve, simultaneous obstruction, consecutive-exponent and seed-size proofs are by @xlh1551. They build on @adammcarter’s balance and path estimates, @PianothShaveck’s 13 seed, and the five-supplier classification. The project reduction that identifies the remaining branch is by @b-ionut-r. The sources preserve the previous contributors’ proofs and attribution. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FiveSparseCertificate
- FiveSparseMass
- FiveSparseRows103
- FiveSparseResidues
- FiveRootThirteenWeights
- FiveSparseRows37
- FiveFiniteSupplier
- FiveSupplierCases
- FiveFinalSuppliers
- FiveSupplierSeeds
- FiveSupplierConsequences
- FivePeriodRow
- FivePeriodBlock0
- FivePeriodBlock1
- FivePeriodBlock2
- FivePeriodBlock3
- FivePeriodBlock4
- FivePeriodBlock5
- FivePeriodBlock6
- FivePeriodBlock7
- FivePeriodBlock8
- FivePeriodBlock9
- FivePeriodBlock10
- FivePeriodBlock11
- FivePeriodBlock12
- FivePeriodBlock13
- FivePeriodBlock14
- FivePeriodBlock15
- FivePeriodBlock16
- FivePeriodBlock17
- FivePeriodBlock18
- FivePeriodBlock19
- FivePeriodBlock20
- FivePeriodBlock21
- FivePeriodBlock22
- FivePeriodBlock23
- FivePeriodBlock24
- FivePeriodData
- FivePeriodTable
- FiveSieveFold
- FiveSieveStates
- FiveSieveFoldBlock0
- FiveSieveFoldBlock1
- FiveSieveFoldBlock2
- FiveSieveFoldBlock3
- FiveSieveFoldBlock4
- FiveSieveFoldBlock5
- FiveSieveFoldBlock6
- FiveSieveFoldBlock7
- FiveSieveFoldBlock8
- FiveSieveFoldBlock9
- FiveSieveFoldBlock10
- FiveSieveFoldBlock11
- FiveSieveFoldBlock12
- FiveSieveFoldBlock13
- FiveSieveFoldBlock14
- FiveSieveFoldBlock15
- FiveSieveFoldBlock16
- FiveSieveFoldBlock17
- FiveSieveFoldBlock18
- FiveSieveFoldBlock19
- FiveSieveFoldBlock20
- FiveSieveFoldBlock21
- FiveSieveFoldBlock22
- FiveSieveFoldBlock23
- FiveSieveFoldBlock24
- FivePeriodArithmetic
- FivePeriodDensityGeneral
- FivePeriodDensity
- FiveRoughBinaryDivisors
- FiveMinimalBinaryDivisors
- FiveExcludedRuns
- UnitaryComponentHeight
- EvenFiveSeedSlices
- FivePrimitiveSeedSizes
- FiveSimultaneousDivisors
- FivePeriodAudit
