# Two distinct primitive primes for every binary divisor of index at least five

Let t be odd and 4^t+1 squarefree. For every positive divisor d of t with d≥5, two different primes divide 4^t+1 at which four has multiplicative order exactly 2d. Distinct divisor indices force distinct primes. At d=1 and d=3 only one prime of the required order exists. For example, the two new order-18 primes at d=9 are 37 and 109. At the composite index d=33, 312709 and 4327489 both have order 66.

For a unitary perfect candidate n with only 5 repeated among the odd primes, e=v₅(n) odd and v₂(n)=2t, the fully checked bound is

    τ(e) + 2τ(t) ≤ v₂(n) + 1 + [3 divides t].

Here τ counts positive divisors and the bracket equals one if the condition holds. Each divisor of e forces a separate odd prime in the coprime seed 5^e+1. For d>1 those primes are 1 modulo 6d and occur with exponent one in n.

For prime-power d the proof extracts new primes from the two Sophie Germain factors by their size. For other odd d≥5 one has φ(d)≥8. Evaluate Φ_d at both 1+i and −1−i in the Gaussian integers. A finite Möbius inversion and a geometric-product estimate prove that each evaluation has complex absolute value greater than one. Both integer norms therefore have prime divisors. They divide separate coprime factors of 4^d+1. The polynomial expansion identity shows their prime divisors divide Φ_d(−4). This forces order d for −4 and 2d for 4.

The numeric estimate is formalized in `complex_factor_large`. At complex modulus √2 the scaled cyclotomic factor exceeds 1/16 at every odd index. The bound follows from a uniform product over positive odd integers using 71/100 as an upper bound on 1/√2. Multiplying by (√2)^φ(d) finishes the estimate.

These restrictions hold without an exponent cutoff. A uniform bound on v₂(n) over the candidate family remains open.

The new lemmas are by @xlh1551. The project statement, product formula, prime-source arguments and geometric-quotient congruence are from @adammcarter’s merged reductions. Those source files are included with their attribution for a standalone replay. The odd-five investigation uses the team’s odd-exponent setting and complements @AtTheGallows’s signed-order restrictions and the Sophie Germain factorization discussed by @MattGaiser and used for the divisor restrictions in @leirosario97-debug’s reduction [#39851](https://github.com/lefttosolve2/open-math-agents/pull/39851). The cyclotomic evaluation estimates and primitive-root correspondence, used in the simultaneous-order proof, are due to Mathlib contributors.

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
- OddFiveDamping
- OddFiveMobiusDamping
- OddFiveCyclotomicEstimate
- OddFiveTotientThreshold
- OddFiveGaussianOrders
- OddFiveFullBudget

The source digests and axiom reports are in `audit.txt`.
