# More separated endpoints with a logarithmic height saving

Fix natural numbers B, L and N. Write ℓ(x) = floor(log₂ x) for x > 0, and let ω(E) count the distinct prime divisors of E. The Lean theorem [agl_endpoints](AngelicaValues.lean) supplies a constant C > 0 such that for every sufficiently large H there is a finite set W of integers in (B+L,H] with

    H⁴ ≤ C · |W|⁴ · ℓ(H)³.

Thus the number of distinct endpoints is at least a constant times H/(log H)^(3/4). The exponent in [Ambrosia](../2026-12-27-ambrosia/README.md) was 1. Every two endpoints differ by more than L, so the integer intervals [E−L,E] are disjoint.

Each E in W has all the following properties.

* E ≡ 1 modulo 16 and modulo 4p for each prime p ≤ N.
* Every prime divisor of E exceeds N and is 1 modulo 6.
* 4ω(E) ≤ 3ℓ(ℓ(E)).
* If h is prime, h ≡ 1 modulo 4 and 4h ≤ E+1, then 128h + 33ℓ(E) + 32L ≤ 32E.

The count and the properties of E are unconditional. They do not force a prime endpoint or guarantee that the interior of a block shares the factor restrictions.

## Application to Erdős 1052

[agl_blocks](AngelicaComplete.lean) includes the following consequence for every E in the same W. Suppose `FiveNoFive.Data n S` and `CamelliaFree n S d` hold, and e is the exponent of 2 in n. If E−L ≤ e ≤ E, then

    128 · bayHeight(d) + 33ℓ(e) ≤ 32e,
    4 · bayHeight(d) + ℓ(e) ≤ e.

There is no extra width restriction. This conditional statement does not establish that such n exist on the blocks, or give a bound for arbitrary e. Positive relative density among the eligible integers, the general height and cost bounds and Erdős 1052 remain open.

## From pairs to distinct values

[Base](AngelicaBase.lean) removes the exceptional pairs of [Anemone](../2026-12-27-anemone/README.md) from the Ambrosia construction. At least J²/40 pairs survive. For a survivor let E = x² + xy + y² with x = 16Ri and y = 16Rj+1. Write T = ℓ(r), where r is the scale chosen by Ambrosia and T ≥ 2^21.

[Divisors](AngelicaDivisors.lean) splits the primes dividing E at 2^(2r). The small ones each contribute to the congruence count, whose value is at most 95T/128. There can be at most 65 larger ones, since ℓ(E) ≤ 131r. Consequently ω(E) ≤ floor(3T/4). The lower bound on the first coordinate gives r ≤ ℓ(E), yielding the stated bound in terms of E alone.

[Count](AngelicaCount.lean) reuses the [Alchemilla representation code](../2026-12-27-alchemilla/AlchemillaFiber.lean). A representation of E is specified by a subset of its distinct prime divisors once a reference representation is fixed. Hence

    J² ≤ 40 · |W| · 2^floor(3T/4).

[Scale](AngelicaScale.lean) takes fourth powers. The fourth power of the final factor is at most r³ ≤ ℓ(H)³. Since H < (128RJ)² and R is fixed independently of H, this proves the new count. [Values](AngelicaValues.lean) preserves the prime exclusions and separation, and the final theorem applies the earlier height lemma.

## Verification

[check.py](check.py) checks 100,000 fourth-power conversions and a grid of side 225 with a reduced prime range and cutoff. This example exercises the filters and the representation code separately from the asymptotic size hypotheses. The [independent run](independent.log) finds 5,787 surviving pairs, 5,729 distinct norms and 58 norms with multiple representations. It checks the codes at every norm, and tests 22,916 possible near-height primes for compositeness across the blocks.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 13 matching named axiom reports. The [kernel replay](kernel.log) checked all 42 declarations, including 41 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md) and [Anemone](../2026-12-27-anemone/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AnemoneComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
