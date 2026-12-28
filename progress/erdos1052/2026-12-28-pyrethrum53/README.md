# When the last exponent of a search interval can be skipped

This is a shortcut for the two remaining high cases in [Protea53](../2026-12-28-protea53/README.md). The common binary odd cost lower bound stays at 12. Both case A and case C remain unresolved.

Consider the last possible exponent c in an interval lo < x ≤ top, where x = p + 1. When the remaining budget j − c is 13, [the tier proof](Pyrethrum53Tier.lean) computes r = `olvRadius 13 (u*top) 12 377` and tests top ≤ r and

    v (2^500 + 1) r (lo + 1) < u 2^500 (r − 13) lo.

The strict inequality persists when lo increases to p. Reducing the child's fraction by the common divisor preserves the inequality and only increases the available radius. The first bound tested by the earlier evaluator therefore settles every candidate at the last exponent.

[The search proof](Pyrethrum53Search.lean) uses this test and the existing factor guard. If either fails, it keeps the original interval. All path and full-key statements have the same meaning as before. The shortcut is valid even if a candidate is composite.

[The pilot](Pyrethrum53Complete.lean) checks tasks 3026 through 3056 in case C, comprising 14 paths, 12 joins and 5 full keys. Its two path roots are 3036 and 3051. The continuation at 3056 uses all four new subordinate keys. An [independent check](check.py) compared the three unsplit calculations to the split tasks. The arithmetic traversal counted 290 intervals and verified the bound for every affected candidate. It would avoid 26,978 of 68,732 product visits excluding initial powers of two, and 763 of 2,057 child calls. See the [counts](independent.log).

The fixed plan now has 739 verified tasks out of 4,027.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 45 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 98 declarations including 82 theorem declarations with one compiler-generated partial recursion helper excluded and no theorem omitted.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Protea53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
