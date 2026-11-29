# Arbitrarily rough divisors excluded from the binary exponent

Consider the unitary-perfect branch where 5 is the only repeated odd prime, m = v₂(n) and e = v₅(n) are at least 16, and e ≡ 2 modulo 4. For every B and N, some odd d>N has no divisor between 2 and B and cannot divide m. A single prime p>5 with p ≡ 5 modulo 24 witnesses each obstruction. Among divisibility-minimal obstruction indices d, every witness has exact multiplicative order 4d for 2 modulo p. The obstruction predicate admits no finite list of forbidden divisors on the odd indices.

The proof starts with the earlier classification forcing m ≡ 2 modulo 4 and every odd prime of 2ᵐ+1 other than 5 to be 1 modulo 12. If d divides m and d is odd, then 2²ᵈ+1 divides 2ᵐ+1. A prime 5 modulo 24 dividing the smaller number rules this out. To construct large rough d, let M be the product of the odd positive integers up to B. Dirichlet's theorem gives arbitrarily large primes p congruent to 6M²−1 modulo 24M². Set d=(p−1)/4. Every small odd divisor of M divides p+1, so it cannot divide d. Since p ≡ 5 modulo 8, Euler's criterion gives 2²ᵈ ≡ −1 modulo p. Descent to a minimal divisor gives the exact order theorem.

In every arithmetic progression of binary exponents compatible with 2 modulo 4, an entire subprogression is excluded by one such prime, with the index coprime to the original modulus. This does not give an upper bound on m. These statements concern m itself, whereas our earlier Fermat-core obstruction concerned v₂(m).

New prime progression, order results and binary-exponent consequences by @xlh1551. The source includes the five-supplier proofs and credits @adammcarter for the existing unitary product and path estimates and @PianothShaveck for the earlier 13 seed. Dirichlet's theorem and the finite-field square criterion for 2 are from Mathlib. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FiveRoughBinaryDivisors
- FiveMinimalBinaryDivisors
- FiveRoughBinaryAudit
