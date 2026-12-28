# Two necessary inequalities for the same terminal set

[The main theorem](Lotus53Complete.lean) `lot_complete` proves that one specific set of terminals satisfies **both** price bounds used in the [cost-12 experiment](../2026-12-28-cost12/README.md). It also proves that these terminals cannot occur in the outside set. The classification of the possible choices and the rejection of their outside continuations are still open in Lean. The uniform odd cost bound for this part of Erdős 1052 remains 12.

## Hypotheses and selection

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, e = ν₂(n) ≥ 17 and K ≤ 12. The binary forest T uses the reachability construction by @tctx in Left to Solve PR #72340. Write hₛ(X) = ∑_{q∈X} νₛ(q+1) and K = ∑_{s∈S} hₛ(T). The anchor forest is T with 3 removed. Take b = 1 if ν₁₁(n) = 2 and b = 0 otherwise. The outside set O consists of the ordinary primes outside T, omitting 31 and 61 when b = 1.

Choose F by intersecting the anchor terminals with the [catalogue](Lotus53Keys.lean) of 40 primes. Call a terminal paid if a support prime divides its shift q+1, and free otherwise. The theorem `lot_parts` splits F into disjoint paid and free subsets with union F. The same set F occurs in all the following conclusions.

* F is disjoint from O.
* For every s, hₛ(F) ≤ hₛ(T). There is equality at 11 when b = 1.
* Both bounds below hold. The catalogue restricts the choices as follows.

| Branch | Available paid primes | Available free primes | Outside discounts |
|---|---:|---|---:|
| b = 1 | 29 | 7, 127, 8191 | 20 |
| b = 0 | 36 | 7, 31, 127, 8191 | 27 |

## Simultaneous bounds

Write m = e + 1 − h₂(T), M = ∏_{s∈S} s^hₛ(T), ρ = 2^(m+1)/(3M), δ = 1 + 2^(-30) and C = (31·61/(32·62))^b. Use the [outside discounts](../2026-12-28-laurel53/README.md) w on Dᵦ at a = 14001/14000, and the [binary factors](../2026-12-28-lilac53/README.md) y with rates aₛ = 1 + tₛ/10⁶ for t = (28,25,25,3,3) in support order.

    a^(16+6b) (1 − 11/2^23) C ρ ∏_{q∈Dᵦ∖F} w(q)
        ≤ a^m (2/3) δ (1 + 1/11^(6−4b)) (1 + 1/17^8)^4

    y(131071) y(524287) (1 − 1/805306368) ∏_{q∈F} y(q)
        ≤ ρ δ ∏_{s∈S} aₛ^(hₛ(T)−hₛ(F)).

The key step is a [lower bound for all unselected terminals](Lotus53Tail.lean). For the [paid terms](Lotus53Paid.lean) with q+1 ≤ 10⁶, a previously certified smooth-number sieve leaves 35 candidates outside the catalogue. At each of them one copy of each applicable rate suffices to give a factor at least 1. Larger shifts satisfy a uniform estimate. For [free terms](Lotus53Free.lean), after accounting for 131071 and 524287, every remaining shift is a power of 2 with odd exponent at least 31. The deficit is bounded by twice the sum of the reciprocal powers, at most 1/805306368. Including either exceptional factor in a lower bound is valid even if that prime is absent.

## Verification

The [independent check](check.py) scans all candidates below 10⁶, checks the two paid lists, the unselected factors and the geometric sum. The lists and discount omissions also match the numerical inputs. The [audit](audit.py) checks 25 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) checked 54 declarations including 43 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Lilac53Complete` and its dependencies on `LEAN_PATH`. The local runs used compact earlier proofs and repeated the new build and kernel replay from the unpacked archive.
