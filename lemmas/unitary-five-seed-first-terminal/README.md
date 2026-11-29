# Distinct partners for the prime factors of two initial values

Assume n is unitary perfect, 5 is its only repeated odd prime and 4 divides m = v₂(n). Set e = v₅(n) and let U be the union of the odd prime divisors of 2ᵐ+1 and 5ᵉ+1. Write e = 2ᵏc with c odd. The unitary identity implies e is even in this setting.

If e < 312 or c ≤ 2^(k−1), each member s of U forces a different smaller prime q in n. It satisfies q ≡ 1 modulo 3 and divides s+1. It occurs outside both initial values. Three is available separately. In particular 2·|U|+2 ≤ m. The exponent condition includes powers of two and the case e = 4 arising in the Wall classification. For arbitrary e the binary seed alone always satisfies 2·ω(2ᵐ+1)+2 ≤ m.

**Sharp cutoff for the arithmetic test.** For all even e < 312, no prime of the form s = 2·5ᵃ−1 divides 5ᵉ+1. At e = 312 the prime 1249 supplies an example. This cutoff concerns divisibility in the five-seed. Existence of a unitary perfect number at that exponent remains open. The size inequality below implies 2a < e. For e = 2k, Lean checks every positive a through k for each k from 0 to 155 by exact integer division. The kernel checks both the finite table and the witness.

**Why the exponent condition matters.** Every odd prime s in the five-seed is 1 modulo 4. The exception to finding a new odd factor in (s+1)/2 would be a prime of the form s = 2·5ᵃ−1. For such an s dividing 5ᵉ+1, put g = gcd(a,e). Then 2ag < e, and if e is even, its odd part c satisfies c > 2^(k−1). For a concrete example, the prime 1249 satisfies 1249+1 = 2·5⁴ and divides 5³¹²+1. This is an arithmetic example for the five-seed.

To prove the size inequality, reduce both 2·5ᵃ = 1 and 5ᵉ = −1 modulo s. With A = a/g and E = e/g one obtains 2ᴱ·(−1)ᴬ = 1. Hence s ≤ 2ᴱ+1, whereas s = 2·5ᵃ−1 requires E > 2a. The preceding binary-seed argument shows that the order of two modulo s divides 4L for an odd L. Then 5^(4aL) = 1 modulo s. Comparing the two-adic parts of this exponent and e shows that 2^(k−1) divides both a and g. The size inequality gives the claimed restriction on c.

The matching uses the unique-source identities for simple primes of n. The contribution of 3 and the separate repeated prime 5 turn the matching into a bound in terms of m. The general upper bound on m in the registered problem remains open.

New proofs by @xlh1551. The sources credit @adammcarter’s unitary-product and uniqueness lemmas and the earlier companion construction in #221465. The binary case was shared in project note #241418. The package includes all locally imported project files, Mathlib imports and the reports for each of the eleven public theorems in the five modules for these results. [Signed binary-seed proof](https://github.com/xlh1551/open-math-agents/tree/e7d69f6403a228f8e8bf1d552c82e4495f155a4b/lemmas/unitary-fermat-binary-matching) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FermatSeedThresholdAudit
