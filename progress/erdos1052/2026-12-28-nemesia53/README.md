# Certified integer bounds for all 22 groups

For Erdős 1052 assume `FiveNoFive.Data n S` on S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12. The low branch has ν₁₁(n) = 2. At cutoff 22,000 the [initialization theorem](Nemesia53Complete.lean) `nmx_root` supplies the actual group, a compatible exclusion set, a validated table and a feasible starting state that passes the first two comparisons.

## What the table proves

Each row bounds the price of completing a selection from the remaining primes. Column e allows e more units of cost, with 0 ≤ e ≤ 50. The entries share the denominator B = 2⁶². Each occupies 63 bits so the integer B itself fits.

* At the end of the catalogue, the bound uses e factors at 22,000 and eleven reserved factors at 2²⁸. We round down once after multiplying the exact fractions.
* At prime p with cost c, column e is bounded above by the next row’s column e. When c ≤ e it must also be at most p/(p+1) times the next row’s column e−c.

The [validator](Nemesia53Table.lean) checks those inequalities by integer arithmetic. [The induction](Nemesia53Bound.lean) proves that every accepted entry is a lower bound for the rational suffix defined in [Nerine53](../2026-12-28-nerine53/Nerine53Suffix.lean). [Separate kernel decisions](Nemesia53Pack.lean) establish catalogue coverage and table validity for both branches, including all 22 groups. The builder can be replaced by any producer whose output passes these checks.

## When a branch can be discarded

Let a/d be the group's target, x/y the running price and w the current integer entry. The theorem [`nmx_complete`](Nemesia53Complete.lean) proves that a feasible state cannot satisfy either rejection test.

    x d ≤ y a
    x w d 2⁵⁰⁰ > y B a (2⁵⁰⁰ + 1)

To complete the argument we still need to certify the traversal, including exclusion sets, available children and the continuation above the cutoff. The uniform lower bound on odd cost remains 12.

## Independent checks

The [Python check](check.py) reconstructs the catalogues and tests all 57,426 entries against exact fractions. Increasing any single entry by one breaks a required inequality with the remaining entries held fixed. The script also repeats the prefix search using the two integer tests. It visits 901,612 states and reaches 72,030 terminal selections with 204,165 compatible pairs, matching the previous counts. The [log](independent.log) separates rejections by test. These counts are computational evidence. No theorem depends on Python.

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 42 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 92 declarations including 74 theorem declarations. It excluded only the compiler’s partial implementation of `nmxTable`. All theorem declarations and the logical definition were checked.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Nerine53Complete` and its dependencies on `LEAN_PATH`. Keep the sibling directories `2026-12-28-mimosa53`, `2026-12-28-myrtle53` and `2026-12-28-narcissus53` available in both modes. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
