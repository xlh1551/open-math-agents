# The outside inequality at 14001/14000

This package proves the outside half of the two price inequalities used by the [conditional cost-12 enumeration](../2026-12-28-cost12/README.md) for Erdős 1052. It supplies the hypothesis about the weights in [Lavender53](../2026-12-28-lavender53/README.md). The other price inequality and the finite classifications still require work.

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost at most 12. As in Lavender53, take b = 1 if ν₁₁(n) = 2 and b = 0 otherwise. Let T be the binary forest of ordinary prime divisors, using the reachability construction by @tctx in Left to Solve PR #72340. Remove 3 from T to form the anchor forest. Write F for the terminals of this anchor forest that occur in a chosen catalogue containing 43 and 373.

## The bound

Put a = 14001/14000. For a set X let charge(X,s) be the sum over q in X of νₛ(q+1). Use

    m = ν₂(n) + 1 − charge(T,2)
    M = ∏_{s∈S} s^charge(T,s)
    ρ = 2^(m+1)/(3M)
    C = (31·61/(32·62))^b.

[The main theorem](Laurel53Complete.lean) `lrw_complete` proves

    a^(16+6b) (1 − 11/2^23) C ρ ∏_{q∈Dᵦ∖F} w(q)
        ≤ a^m (2/3) (1 + 2^(-30)) (1 + 1/11^(6−4b)) (1 + 1/17^8)^4.

Here D₀ contains the 27 discounted terminals in [the weights](Laurel53Weights.lean). D₁ has 20 entries after deleting 31, 241, 967, 3343, 4597, 4663 and 5323. The same F satisfies the disjointness and charge constraints of Lavender53, including exact accounting at 11 when b = 1.

## Why the table suffices

* [Coverage](Laurel53Coverage.lean) uses induction on the outside prime q. Every ordinary prime dividing q+1 is smaller and occurs at most once. For q below 14,000 the other factors are among 2 and the five support primes, each occurring at most 13 times. Thus q+1 divides the product of the 183 listed primes times (2·11·17·19·53·79)^13. [The finite test](Laurel53Rows.lean) handles every candidate congruent to 1 modulo 6 below the cutoff.
* [The local comparisons](Laurel53Price.lean) use a multiplier a^ν₂(q+1) · q/((q+1)w(q)) ≥ 1. Outside the table, sufficiently large primes need weight 1. For 112 rows one smaller child suffices. The row at 6277 needs both 43 and 73 because 6278 = 2·43·73. The other rows have weight 1 or belong to the discount list.
* Each ordinary child can contribute its multiplier at most once. Multiplying the local inequalities and cancelling weights gives the required bound for a closed outside forest. The eleven-prime selection and disjointness theorems then give the displayed comparison.

## Verification

The [independent check](check.py) reconstructs the graph and weights from the support, verifies the local comparisons and tests 100 closed forests. The 183 entries and both discount lists were also compared with the numerical inputs. Lean proves the inequality for arbitrary forests meeting the hypotheses.

The [audit](audit.py) checks 45 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) checked 133 declarations including 103 theorem declarations with zero omissions. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Lavender53Eleven` and its dependencies on `LEAN_PATH`. The local runs used compact earlier proofs and repeated the new build and kernel replay from the unpacked archive.
