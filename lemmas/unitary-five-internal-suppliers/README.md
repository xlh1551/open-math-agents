# Five possible suppliers of three when the exponent of five is two modulo four

Let n be unitary perfect, with 5 as its only repeated odd prime. Put m = v₂(n), e = v₅(n). Assume m ≥ 16, e ≥ 16, and e ≡ 2 mod 4. Then m ≡ 2 mod 4. Exactly one of the simple prime factors p supplies 3 through p+1, and it belongs to {11, 23, 29, 47, 59}. This p divides neither 2ᵐ+1 nor 5ᵉ+1. Another simple prime y ≡ 1 mod 3 satisfies p | y+1. Every odd prime divisor of either starting value, apart from 5, is 1 modulo 12. These conclusions use no preliminary sieve hypotheses on m. The uniform upper bound on m remains open.

Since 13 divides 5ᵉ+1, no simple prime can supply another 13. Moreover, 13 is the unique prime supplying 7 through 13+1. This fixes the chain weight above 7 exactly. If every supplier of 3 had size at least 283, the two-dimensional terminal-product bound would be strictly below two. A finite check filters all smaller candidates using primality, repeated factors of 3, compulsory sources and their successors. If 113 were the supplier, the same argument would force 37, putting 19 in the balance twice. Sharper parent estimates remove 191, 227 and 239. Finally a dedicated 38-row rational certificate excludes 149, with upper bound below 1.99911. Each finite check uses Lean kernel reduction.

Modular periods exclude all five primes from 5ᵉ+1. The only possible binary exception is 29, and 29 | 2ᵐ+1 would also imply 113 | 2ᵐ+1; these would both supply 3. Thus the unitary product identity forces an additional simple y above p. The earlier four-divisible binary companion would have to belong to the binary seed, which proves the unconditional restriction on m. Primes in either seed other than 2 or 5 must then be 1 modulo both 3 and 4.

Original finite certificates, bounds and consequences by @xlh1551, using @adammcarter’s unitary balance, source uniqueness and chain master. The 13 seed in this branch also appears in @PianothShaveck’s merged reduction. The signed package includes the relevant source closure and the earlier companion argument. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FiveSupplierAudit
