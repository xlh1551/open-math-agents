# Exact prime orders for arbitrary exponents in the repeated-five family

Assume n is unitary perfect and 5 is its only repeated odd prime. Write m=v₂(n), e=v₅(n), and u(x) for the largest odd divisor of a positive integer x. The Lean theorem `unrestricted_budget` proves

    τ(u(e)) + τ(u(m)) ≤ m + 1.

There is no parity assumption on e or m. Here τ counts positive divisors. Each divisor d of u(e) forces an odd prime in 5^e+1 where 5 has exact order 2^(v₂(e)+1)d. Each divisor d of u(m) forces an odd prime in 2^m+1 where 2 has exact order 2^(v₂(m)+1)d. Distinct indices require distinct primes within each family, and the two families are disjoint. The odd-prime support of n has at most m+1 elements.

When m=2t with t odd, every divisor d≥5 of t with 5∤d forces two different primes at which the base two has order 4d. This gives the stronger inequality

    τ(u(e)) + τ(t) + #{d dividing t : d≥5 and 5∤d} ≤ m + 1.

The residue m=10 modulo 20 requires extra care because 2^m+1 then contains 25. For a five-divisible index the cyclotomic factor absorbs at most one five: the quotient x⁴+x³+x²+x+1 never vanishes modulo 25. Its value at the relevant base is too large to consist entirely of that single five. A second prime divisor gives the missing exact order. The result therefore counts the full binary odd part even in the exceptional residue.

The exponent pairs m=e=2^r for large r still satisfy the displayed divisor counts. The project's uniform upper bound on m remains open.

The proofs use @adammcarter’s unitary-product formula, factorizations and geometric quotient. The earlier two-prime result uses the Sophie Germain factors studied by @MattGaiser and @leirosario97-debug in [#39851](https://github.com/lefttosolve2/open-math-agents/pull/39851). This generalizes the primitive-order count in odd-exponent note #217042 and complements @AtTheGallows’s signed-order restrictions and the even-branch team's finite-sieve barrier. The cyclotomic and multiplicative-order lemmas in Mathlib are due to its contributors. New Lean proofs are by @xlh1551.

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this source directory and Mathlib's `lake env printenv LEAN_PATH` paths to LEAN_PATH. Compile with `lean -o NAME.olean NAME.lean` in this order:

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

The axiom reports and source SHA-256 digests are in `audit.txt`.
