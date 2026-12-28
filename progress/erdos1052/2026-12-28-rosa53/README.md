# Case C is excluded and the first ten outside primes are fixed

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`.

[Theorem rsa_complete](Rosa53Complete.lean) proves that O has at least 32 elements and that its elements below 1214 are exactly

    37, 43, 73, 241, 373, 577, 607, 967, 1153, 1213.

In particular, 607 and 1213 are forced, and 631 and 1087 are excluded. The only remaining alternative is case A. Theorem `rsa_pending` shows that proving task 2750 alone would contradict the hypotheses.

## Proof and coverage

[Robinia53](../2026-12-28-robinia53/README.md) reduced the branch with 631 to task 3817. The new decision modules close both children 3704 and 3816. Joining them gives 3817 and the remaining joins give [task 4004](Rosa53Root.lean), excluding case C. Applying the earlier A or C classification yields the result.

The [independent check](check.py) matches the 1,861 starting states of task 3817 against the split search with multiplicity. Both searches visit 24,211 states and perform 4,007 interval scans. The check also reconstructs all 22,668 starting states of C across 458 leaves and verifies that its 979 tasks form one tree. This package supplies 320 tasks, including 50 keys, 126 paths and 144 joins.

The fixed group 13 plan has 1,687 verified tasks out of 4,027. There are 2,321 tasks left under A and 19 additional joins for the original empty prefix. The common cost bound is still 12. The upper bound for ν₂(n) and Erdős 1052 remain open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 339 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 480 declarations including 430 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Robinia53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-pyrethrum53`, `2026-12-28-quince53`, `2026-12-28-ranunculus53`, `2026-12-28-robinia53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
