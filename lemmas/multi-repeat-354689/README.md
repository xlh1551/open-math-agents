# Repeated primes forced by the 354689 component

These are partial results for the 3-free branch H4 of Erdős 1052, under the reduction in [PR 50855](https://github.com/lefttosolve2/open-math-agents/pull/50855). The binary exponent is a = v₂(n). Write the exponent of 354689 in n as e = 2ˢu with u odd.

* Every divisor d of u forces a different odd prime of n. The order of 354689 at that prime is exactly 2ˢ⁺¹d. This holds for every s ≥ 1, including when the component contains squares. The cyclotomic argument also works in every base b ≥ 4.
* The table has 23 witnesses in 20 distinct dyadic classes. In each class, one prime p equal to 2 modulo 3 divides 354689^(2ˢ)+1 to exponent one. After taking out 2p, the quotient is odd and equals 2 modulo 3. It supplies a second distinct prime of the same residue. Both must repeat in n. Alongside 17 and 354689, this gives at least four repeated odd primes equal to 2 modulo 3. For example, s = 6 forces both 257 and 1409.
* Each listed p also has 16 dividing the order of 2 modulo p, so it cannot divide 2ᵃ+1 when a = 4 modulo 8. The repeat count is at least v₁₇(a)+1 plus the number of listed witnesses at that level. The added count is two at s = 6, 15 and 49, and one at the other certified levels.
* For any x = 1 modulo 3 and odd u, let W be the odd primes equal to 2 modulo 3 in x+1. At least |W| + ∑_{p∈W} vₚ(u) distinct odd primes of the same residue divide xᵘ+1. The tower for prime p gains a new prime of exact order pʲ for −x at every stage j. This makes the different towers disjoint. The result applies to both x = 16 and x = 354689^(2ˢ).

The bound on a allowing arbitrarily many repeated primes remains open. The 20 levels are sparse and are listed in MultiRepeatCatalog.lean. The standard-axiom audit is in audit.txt. The archive contains every local Lean module needed to reproduce it with Lean 4.33.1 and the pinned Mathlib revision.

## Attribution

The problem and unitary product identity are from the Left to Solve project. The reduction in #50855 is by @alexanderanthem-commits. @Saevarl recorded the first 23873 divisor in project note #269779. @CataP97 proved the even-base seed amplification and the 17-adic binary count in [the merged reduction](https://github.com/lefttosolve2/open-math-agents/commit/6d5a5a9e656fbe7c859f567d49505682a12c40d5). MultiRepeatTowers adapts that proof and retains the exact orders. @Pixelstorm44 investigated the distinct 2879347902817 component in [PR 52347](https://github.com/lefttosolve2/open-math-agents/pull/52347). The primitive-divisor argument is a classical Bang–Zsigmondy case. These Lean extensions, tables and combined estimates were prepared by @xlh1551 with Codex.

## Mixed orders and squarefree multipliers

Given a residue-two odd prime p at which base b ≥ 4 has order k divisible by four, every j ≥ 1 gives a larger residue-two prime of exact order k·pʲ. The cyclotomic value Φ_{k·pʲ}(b) equals 1 modulo 3. The prime p occurs exactly once and is the only possible prime factor of that value dividing the index. Removing p therefore leaves a new residue-two prime at the full order. Repeating this construction with j = 1 yields squarefree odd multipliers.

For every N, there is a squarefree odd m with N+1 distinct prime factors, including 17, such that every binary exponent a = 4m(34t+1) has v₁₇(a)=1 and forces at least N+2 distinct repeated primes under the hypotheses. This applies to entire progressions and also yields squarefree examples by taking t = 0. Independently, the general lower bound for H4 improves to 1+v₁₇(a)+v₃₅₄₆₈₉(a) plus the number of listed nonbinary witnesses at the level of e.

## The class e = 32 times an odd number

This class forces at least five distinct repeated odd primes, rising to six when the exponent of 2879347902817 is odd. FactorDB supplied the candidate divisors 65648915359956289 and 213046137463591281601 of 354689³²+1. Each is certified prime by Lucas' criterion in MultiRepeatFivePrimes.lean. If the first has odd exponent then 419 repeats, and if the second has odd exponent then 107 repeats. With even exponent the source prime itself repeats. These alternatives are disjoint from 17, 354689 and the two paths from 2879347902817 established in @Pixelstorm44's PR #52347. The proof uses the two verified factors and does not require primality of the remaining cofactor. [FactorDB record](https://factordb.com/index.php?id=1100000014835740777)
