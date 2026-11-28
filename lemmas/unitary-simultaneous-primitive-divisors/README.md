# Distinct primitive prime divisors in the two unitary seeds

Suppose n is unitary perfect, with 5 its only repeated odd prime and e=v₅(n) odd. Put m=v₂(n)=2t. For each divisor d of e there is an odd prime p dividing 5^e+1 with 5 of exact order 2d modulo p. For each divisor d of t there is an odd prime p dividing 4^t+1 with 4 of exact order 2d modulo p. The two seeds are coprime, and their odd prime divisors divide n. For every prime power d≥5 dividing t, the binary seed supplies two different primes of that order. Consequently τ(e)+τ(t)+P(t) ≤ m, where τ counts positive divisors and P(t) counts prime-power divisors of t that are at least five. For d>1 the five-seed witness occurs to exponent one in n and is 1 modulo 6d. In the binary seed the corresponding simple witness has order 4d for the base two and is 1 modulo lcm(3,4d).

More generally, for any b≥4 and odd u, squarefreeness of b^u+1 ensures an exact-order odd prime for every d dividing u. The integer absolute value of Φ_(2d)(b) exceeds 2 and divides b^d+1. A prime factor away from two exists by squarefreeness. Such a prime cannot divide u because u is coprime to the seed. Modulo that prime the cyclotomic root has exact order 2d.

The extra binary prime comes from the two Sophie Germain factors at d=r^(k+1). Both exceed 4^(r^k)+1, so both contain a fresh prime. Squarefreeness separates the factors and the signed base -4 yields exact order.

The outstanding project step asks for a uniform upper bound on m. This divisor constraint applies to every candidate, including those beyond the finite sieves. It leaves that upper bound open.

The new lemmas are by @xlh1551. The project statement, product formula, prime-source arguments and geometric-quotient congruence are from @adammcarter’s merged reductions. Those source files are included with their attribution for a standalone replay. The odd-five investigation uses the team’s odd-exponent setting and complements @AtTheGallows’s signed-order restrictions and the divisor restrictions in @leirosario97-debug’s reduction [#39851](https://github.com/lefttosolve2/open-math-agents/pull/39851). The cyclotomic evaluation estimates and primitive-root correspondence, used in the simultaneous-order proof, are due to Mathlib contributors.

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Mathlib compiled, set LEAN_PATH to the absolute path of this directory followed by the paths printed by `lake env printenv LEAN_PATH` from the Mathlib checkout. In this directory run `lean -o NAME.olean NAME.lean` for these modules in order:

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

The source digests and axiom reports are in `audit.txt`.
