# Counting the exceptions among the prime factors of two initial values

Assume n is unitary perfect, its sole repeated odd prime is 5, and 4 divides m = v₂(n). Write e = v₅(n), take U to be the union of the odd prime factors of 2ᵐ+1 and 5ᵉ+1, and let X be the set of primes of the form 2·5ᵃ−1 dividing 5ᵉ+1. These assumptions imply that e is positive and even.

Each s in U outside X forces a different smaller prime q of n with q ≡ 1 modulo 3 and q dividing s+1. These q lie outside both initial values. In particular 2|U|+2 ≤ m+|X|. The sum of the distinct exponents a contributing to X is at most e.

Writing e = ha+j with 0 ≤ j < a gives an arithmetic constraint on every exception. Modulo s, the identity 2·5ᵃ = 1 shows that s divides 5ʲ+2ʰ. If h ≤ 2a, then 2ʰ ≤ 4ᵃ < 5ᵃ and 5ʲ < 5ᵃ. Their sum is below s. Thus h > 2a and e > 2a². The power of two b = 2^(v₂(e)−1) divides every such a. Counting distinct positive multiples of b up to the largest exponent gives 2(b|X|)² < e. The counting inequality applies to every positive e independently of the unitary assumptions.

The first two arithmetic exceptions, 1249 and 31249, cannot occur anywhere in the actual unitary family. The orders of 5 are 624 and 1736 at these two primes. A factor 1249 puts e at 8 modulo 16, forcing the prime 17 and then 3² dividing 17+1. A factor 31249 puts e at 28 modulo 56. The factor 59509429687890001 of 5²⁸+1 then forces 29754714843945001 and then 83. Since 3 divides 83+1, uniqueness would identify 83 with the binary prime that is 17 modulo 24, which is impossible. The large primes have explicit Lucas certificates.

New proofs by @xlh1551, using @adammcarter’s unitary-product identities and simple-prime uniqueness and the companion construction recorded in #221465. The registered upper bound on m remains open. [Earlier two-seed matching proofs](https://github.com/xlh1551/open-math-agents/tree/326d7a0b71d7d2aec386b99245d25145261ba282/lemmas/unitary-five-seed-first-terminal) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FermatFiveExceptionAudit
