# An interval for the least missing prime

For Erdős 1052, take S = {11,17,19,53,79} and assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and the two branch equivalences in [`orr_complete`](Orris53Complete.lean). We want to extend the [remaining cost-12 cases](../2026-12-28-oleander53/README.md) past the prefix of primes below 22,000.

Suppose L bounds the remaining primes from below, j is the unspent cost, and v/u represents the target divided by the current product. After the short tests we use the [guard](Orris53Range.lean) at level (k,H) with R ≥ max(L,j), v < u and k+1 ≤ j. It checks

    u R^(j−k) ≤ 2^H      and      v (2^500+1) R < u 2^500 (R−j).

Write c = j−k−1 and y = u 2^500 (R−k−1). The [integer bounds](Orris53Scale.lean) on the least missing prime p then read

    max(L, floor(v/(u−v))+1) ≤ p
    p+1 ≤ min(R, floor(c y/(y−v (2^500+1) R))).

The second endpoint includes the shift p+1. Hence equal endpoints leave no possible prime. An actual p has residue 1 modulo 6, spends between 1 and c units and has every odd factor of p+1 in S or among the available children.

The theorem `orr_complete` shows that if a search succeeds on a feasible state, its interval test must succeed for an actual least prime. Theorem `orr_next` transfers feasibility to the new state, subtracting the exact cost, cancelling the new ratio and updating the available children. These are general implications. No additional group is eliminated here.

The [arithmetic check](check.py) tests 252 rounding examples per endpoint and 80 valid intervals across the 16 selections of group 21 left by the short tests. Ten selections admit an empty interval.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 10 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 31 declarations including 20 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Oleander53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
