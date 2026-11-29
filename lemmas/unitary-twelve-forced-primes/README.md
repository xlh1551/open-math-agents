# Twelve compulsory primes and a residue restriction for the exponent of two

Let n be unitary perfect, with 5 as its only repeated odd prime. Put m = v₂(n) and e = v₅(n), both at least 16. Whenever m is odd or divisible by 65536, all twelve primes 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157 and 199 divide n exactly once. The combined theorem uses the binary sieve in the registered problem to obtain 65536 | m whenever 4 | m. In particular e ≡ 2 mod 4 requires m ≡ 2 mod 4 under that sieve. The uniform upper bound for m is open.

Each chain follows the least odd prime divisor other than 5 of p+1. A finite table gives an upper weight for each relevant chain. Its rows verify every potential parent below an explicit cutoff. A parent is excluded by a proper divisor, a smaller eligible child, or the hypothesized absence of a prime. Above the cutoff the universal rational bound (p+1)/(p−1) applies. Three has no parent when m is odd, because it divides 2ᵐ+1. When 65536 divides m, its parent is at least 131073 by the order of two modulo a binary seed prime. We use the same conservative weight for three in both cases.

The twelve individual certificates remove one prime at a time from the product bound, including its effect on upstream weights. In every case the bound falls below two. For example removing 103 gives a bound smaller than 1.996. All comparisons use exact rational arithmetic in the Lean kernel. If e ≡ 2 mod 4 then 13 divides 5ᵉ+1. A compulsory 103 would supply another factor of 13 through 103+1. Since 13 is simple, this is impossible.

New sparse certificate framework, tables and consequences by @xlh1551. The reproducible proof includes @adammcarter’s unitary product, chain bound and geometric estimates. The parent reduction of @PianothShaveck already identified 13 as a seed in this class and proved several related exclusions. The companion construction and two-dimensional leaf bounds are from the preceding shared packages. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FiveSparseRows7
- FiveSparseRows13
- FiveSparseRows19
- FiveSparseRows31
- FiveSparseRows37
- FiveSparseRows61
- FiveSparseRows73
- FiveSparseRows79
- FiveSparseRows127
- FiveSparseRows157
- FiveSparseRows199
- FiveSparseForcedSet
- FiveSparsePrimeAudit
