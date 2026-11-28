# Exactly three exceptions to the two-prime divisor bound

Suppose n is unitary perfect and 5 is the only odd prime whose square divides n. Write m=v₂(n)=2t with t odd, and e=v₅(n). For every divisor d≥7 of t there are two different prime divisors of 2^m+1 for which the multiplicative order of 2 is exactly 4d. This holds for both parities of e and also when 5 divides d. For d=1,3,5 the only possible primes of order 2d for base four are respectively 5, 13 and 41. Thus these are exactly the exceptions, whenever they divide t. At d=15 the two primes are 61 and 1321.

Counting these primes and the distinct primes from the five-power component gives

    τ(oddPart(e)) + 2τ(t) ≤ m + 2 + [3 divides t] + [5 divides t].

Here τ counts positive divisors and a bracket is one when its condition holds. Primes for different d have different orders. The five-power component is coprime to the binary component. The uniform bound on m sought in the project is open.

To obtain the second prime at multiples of five, evaluate the d-th cyclotomic polynomial at both 1+i and −1−i. Their norms divide different factors of 4^d+1. For odd multiples of five outside 5 and 15, φ(d)≥16, and the quantitative cyclotomic estimate puts each norm above 25. Each norm divides the square of the absolute value of Φ_d(−4). The latter contains at most one factor of five, so each norm has a different-from-five prime divisor. Coincidence of these two primes would force its square to divide n. Their order follows from the cyclotomic primitive-root criterion. Lean checks the index 15 directly.

The new proofs are by @xlh1551. They use @adammcarter’s unitary-product and source lemmas, the Sophie Germain splitting discussed by @MattGaiser and @leirosario97-debug, @AtTheGallows’s signed-order observation, and Mathlib’s polynomial and primitive-root results. @Exten298 also identified the exponent/seed common-prime obstruction. @jaredwilder’s pure-power examples explain why exponent divisor counts alone leave the full bound open.

With Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, add this directory and Mathlib's paths from `lake env printenv LEAN_PATH` to LEAN_PATH. In this directory compile each module with `lean -o NAME.olean NAME.lean` in the order below. The file audit.txt records source digests and axiom reports.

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
- OddFiveDamping
- OddFiveMobiusDamping
- OddFiveCyclotomicEstimate
- OddFiveTotientThreshold
- OddFiveGaussianOrders
- OddFiveFullBudget
- UnitaryComponentHeight
- EvenFiveGenericOrders
- EvenFiveSeedSlices
- EvenFiveSimultaneousOrders
- EvenFiveExceptionalIndex
- EvenFiveFullOrders
- EvenFiveQuantitativeEstimate
- EvenFiveSmallIndices
- EvenFiveTotientAtFive
- EvenFiveGaussianFive
- EvenFiveSharpBudget
- EvenFiveExactExceptions
