# The cost of primes forced by both starting values

Assume n is unitary perfect with 5 its only repeated odd prime. Set m = v₂(n), e = v₅(n) and assume 4 divides m. The simple primes are the odd prime divisors of n other than 5. Let U be the odd prime factors of (2ᵐ+1)(5ᵉ+1), and X the primes of the form 2·5ᵃ−1 dividing 5ᵉ+1. Let T count **all** simple primes of that form, wherever they occur in n, and let H count simple primes congruent to 3 modulo 4.

The proof gives the inequalities |U|+1 ≤ H+T, 3|U|+2 ≤ m+|X|+T and 3T(T+1) ≤ 2e. In particular, if d = max(0, 3|U|+2−m−|X|), then 3d(d+1) ≤ 2e. This estimate holds at every exponent, including above the range of any finite check.

The exact number of available factors of two is m = ∑ v₂(q+1), with the sum over simple primes q. Every q which is 3 modulo 4 uses at least two factors. If q is 1 modulo 4 and q+1 has an odd prime factor other than 5, the proof assigns a unique smaller prime outside both starting values (using the known companion for the source of 3). This applies to primes already forced by earlier primes. Counting all these assignments gives the bound on H+T. The previous matching of the starting primes supplies the second inequality. For a prime 2·5ᵃ−1 the exponent a must be 0 or 4 modulo 6. Three eliminates odd a and seven eliminates a equal to 2 modulo 6. Distinct eligible a give distinct positive values of floor(a/3), and their sum a is bounded by e. This proves the quadratic cost of T.

At e = 2 or e = 4, T is zero. At e = 2 the factor 13 forces 7, whose successor costs three powers of two. At e = 4, 313 forces 157 and then 79, whose successor costs four powers of two and contributes one power of five. This leaves too little of the five-exponent for any pure-five leaf. The resulting bounds are 3|U|+3 ≤ m and 3|U|+4 ≤ m respectively.

New proofs by @xlh1551 using @adammcarter’s unitary-product identities and the companion construction shared in #221465. The registered upper bound on m remains open. [The earlier matching and exceptional-prime estimates](https://github.com/xlh1551/open-math-agents/tree/469fd49fc7d1d11a83de3bb5b1ec37cd06d44fc9/lemmas/unitary-quinary-exception-bound) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FermatForestBudget
- FermatForestLeaves
- FermatForestConsequences
- FiveForestBudgetAudit
