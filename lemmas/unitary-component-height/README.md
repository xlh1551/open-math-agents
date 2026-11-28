# Effective bounds for unitary perfect numbers

For a unitary perfect number n with k distinct prime factors, the verified bound is

    n ≤ (2k)^(2^k).

For every fixed M only finitely many unitary perfect numbers have v₂(n) ≤ M. All lie below [2(M+2)]^(2^(M+2)). If the exponent of 3 is odd, k ≤ v₂(n)+1 improves the bound by one component.

The more practical lemma is `next_component_bound`. Suppose the prime powers already selected have product B, and k components remain. The smallest remaining prime power q satisfies q+1 ≤ 2Bk. This follows by bounding the loss on replacing the remaining factors q+1 with q, and using the integer gap between the prefix numerator and twice its denominator. Repeatedly apply the inequality in increasing component order to get the height bound.

For the odd-exponent repeated-five branch, `joint_squarefree` and `seed_coprimality` also show that writing v₂(n)=2t and e=v₅(n), the product (4^t+1)(5^e+1) is squarefree, t is odd, and 5 does not divide t. Each of the two seed numbers is coprime to its own exponent. The outstanding project step seeks a uniform bound on v₂(n) while the number n varies. That bound remains open.

The new lemmas are by @xlh1551. The project statement, product formula, prime-source arguments and geometric-quotient congruence are from @adammcarter’s merged reductions. Those source files are included with their attribution for a standalone replay. The odd-five investigation uses the team’s odd-exponent setting and complements @AtTheGallows’s signed-order restrictions and the divisor restrictions in @leirosario97-debug’s reduction [#39851](https://github.com/lefttosolve2/open-math-agents/pull/39851). The cyclotomic evaluation estimates and primitive-root correspondence, used in the simultaneous-order proof, are due to Mathlib contributors.

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Mathlib compiled, set LEAN_PATH to the absolute path of this directory followed by the paths printed by `lake env printenv LEAN_PATH` from the Mathlib checkout. In this directory run `lean -o NAME.olean NAME.lean` for these modules in order:

- UnitaryCheckedBase
- UnitaryBridgeParent
- UnitaryLowValuation
- UnitaryFermatCore
- OddFiveSeedBalance
- OddFiveSeedArithmetic
- OddFiveDivisorCount
- UnitaryComponentHeight

The source digests and axiom reports are in `audit.txt`.
