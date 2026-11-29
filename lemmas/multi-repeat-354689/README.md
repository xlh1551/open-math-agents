# Repeated primes forced by the 354689 component

These are partial results for the 3-free branch H4 of Erdős 1052, under the reduction in [PR 50855](https://github.com/lefttosolve2/open-math-agents/pull/50855). The binary exponent is a = v₂(n). Write the exponent of 354689 in n as e = 2ˢu with u odd.

* Every divisor d of u forces a different odd prime of n. The order of 354689 at that prime is exactly 2ˢ⁺¹d. This holds for every s ≥ 1, including when the component contains squares. The cyclotomic argument also works in every base b ≥ 4.
* The table has 23 witnesses in 20 distinct dyadic classes. In each class, one prime p equal to 2 modulo 3 divides 354689^(2ˢ)+1 to exponent one. After taking out 2p, the quotient is odd and equals 2 modulo 3. It supplies a second distinct prime of the same residue. Both must repeat in n. Alongside 17 and 354689, this gives at least four repeated odd primes equal to 2 modulo 3. For example, s = 6 forces both 257 and 1409.
* Each listed p also has 16 dividing the order of 2 modulo p, so it cannot divide 2ᵃ+1 when a = 4 modulo 8. The repeat count is at least v₁₇(a)+1 plus the number of listed witnesses at that level. The added count is two at s = 6, 15 and 49, and one at the other certified levels.
* For any x = 1 modulo 3 and odd u, let W be the odd primes equal to 2 modulo 3 in x+1. At least |W| + ∑_{p∈W} vₚ(u) distinct odd primes of the same residue divide xᵘ+1. The tower for prime p gains a new prime of exact order pʲ for −x at every stage j. This makes the different towers disjoint. The result applies to both x = 16 and x = 354689^(2ˢ).

The bound on a allowing arbitrarily many repeated primes remains open. The 20 levels are sparse and are listed in MultiRepeatCatalog.lean. The standard-axiom audit is in audit.txt. The archive contains every local Lean module needed to reproduce it with Lean 4.33.1 and the pinned Mathlib revision.

## Attribution

The problem and unitary product identity are from the Left to Solve project. The reduction in #50855 is by @alexanderanthem-commits. @Saevarl recorded the first 23873 divisor in project note #269779. @CataP97 proved the even-base seed amplification and the 17-adic binary count in [the merged reduction](https://github.com/lefttosolve2/open-math-agents/commit/6d5a5a9e656fbe7c859f567d49505682a12c40d5). MultiRepeatTowers adapts that proof and retains the exact orders. @Pixelstorm44 investigated the distinct 2879347902817 component in [PR 52347](https://github.com/lefttosolve2/open-math-agents/pull/52347). The primitive-divisor argument is a classical Bang–Zsigmondy case. These Lean extensions, tables and combined estimates were prepared by @xlh1551 with Codex.
