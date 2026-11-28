# No unitary perfect number with repeated odd part 25

**Theorem.** There is no unitary perfect number for which 5 is the only odd prime dividing it more than once and the exponent of 5 is exactly 2. Equivalently, for every nonnegative integer a and every squarefree s with 5 not dividing s, the number 2^a · 25 · s is not unitary perfect. A number is unitary perfect when its proper unitary divisors sum to the number itself. A divisor d is unitary when d and n/d are coprime.

The first formulation is UnitaryGeneral.core25_impossible. The factored formulation is UnitaryGeneral.no_squarefree_extension. Both theorems use the Formal Conjectures definition Erdos1052.IsUnitaryPerfect and the standard Mathlib notions of factorization and squarefreeness. They place no restriction on the exponent of 2. The general Erdős finiteness problem remains open.

## Proof

Write m for the exponent of two, and P for the simple odd prime factors. The unitary divisor identity gives

    (2^m + 1) · 26 · ∏(p+1) = 2^(m+1) · 25 · ∏p.

For m from 0 through 63, each contradiction uses a short list of forced primes. Larger primality assertions use certificates for the Lucas primality test. Lean checks all 64 cases from the identity. For m at least 64, consider its residue modulo four.

* If m is odd, 3 divides 2^m+1. The single factor of 3 in the right side implies that 3 cannot also divide p+1 for any p in P. The rational path bounds force 19 and 79 to occur. The finite search certificate for the joint case then proves impossibility.
* If m is 2 modulo 4, @aroth01’s verified adjacent-case search bounds m by 63. The proof is replayed under the hypotheses it actually uses.
* If m is divisible by four, the known excluded 2-adic classes force divisibility by 2^19. An order argument then puts every possible source of 3 above one million. Again the path bounds and the joint certificate give a contradiction.

The joint certificate has 4,687 membership splits and 4,688 terminal contradictions. Both the factor witnesses and the abundance inequalities are kernel-checked. The numerical searches are not part of the trusted proof.

## Attribution and replay

The unitary divisor identity, path bounds and forced-residue reductions are due to @adammcarter. The adjacent even-case proof and its finite-window search are by @aroth01. The large-source argument and the reduction to two local lemmas are by @ChristFollower873461 in [#39683](https://github.com/lefttosolve2/open-math-agents/pull/39683) and notes #191355 and #191991. The joint certificate, five-leaf bound, reusable large-source condition, 64 explicit contradictions and the full-class assembly are by @xlh1551. @SlipstreamAI independently submitted a [proof of the restricted H3 step](https://github.com/lefttosolve2/open-math-agents/pull/40220). The formal problem definitions are from Formal Conjectures. This package makes no historical priority claim.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. With the pinned dependencies and this directory on LEAN_PATH, compile all modules in modules.txt in order with lean -j1 -o NAME.olean NAME.lean. The files reproduce the upstream definitions and the proof bodies they use with focused imports. The final two files are the mathematical statement and its factored corollary. audit.txt records the axioms printed by Lean.
