# At least 36 outside primes and an exact set of terminal keys

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Write O = `kdnOutside n S false`.

[Theorem rsx_complete](Rosemary53ThirtySix.lean) strengthens the [previous lower bound](../2026-12-28-rosa53/README.md) on the size of O from 32 to 36. Both remaining branches contain the same set V of 17 primes.

    37, 43, 73, 241, 373, 577, 607, 967, 1153, 1213, 1291,
    1933, 2311, 3001, 4027, 4597, 4621

The [classification and selection proofs](Rosemary53Complete.lean) give the following two alternatives in `rsm_cases`. Proving both outstanding decisions would contradict `rsm_pending`.

| Branch | Members of O below the cutoff | Cutoff excluded | Task | Starting states |
|---|---|---:|---:|---:|
| G | V together with 3343 | 6277 | 852 | 1,100 |
| H | V | 4663 | 2565 | 8,811 |

The 17 common primes leave only one compatible selection among the terminal keys. Theorem `rsm_mask` identifies `lotChosen n S` exactly.

    7, 31, 67, 127, 151, 157, 211, 271, 631, 1087, 1801, 2887, 3391, 8191

The product of the 14 values q+1 equals 2⁵⁹ × 532277709991781423. These shifts exhaust every odd support prime's contribution. By `rsm_source`, any other q in the source forest rooted at 2 has q+1 coprime to every member of S.

## Why 35 is impossible

Theorem `rsm_count` first gives 35 by reserving 13 large primes and bounding four other factors. To go further, suppose that O has at most 35 members. Removing V leaves at most 18. The reduced denominator forces at least 13 of them to be at least 2³⁸. For the at most five other primes, the product of p/(p+1) would have to lie in an interval of width less than 4.73 × 10⁻¹¹.

We enlarge that interval to [0.9991817624, 0.9991817625]. Below 25,000 there are at most 33 candidates in G and 37 in H. At each candidate the scan either includes it once or passes over it. A branch ends when the product is already too small or even the smallest possible remaining factors would leave it too large. The final comparison allows arbitrary factors at least 25,000. The [independent check](check.py) repeats these tests with exact fractions and rejects all branches in 627 and 1,845 visits respectively.

## Coverage

Of the 29,793 starting states in A, earlier tasks 38 and 427 accounted for 491. This package adds 153 paths and 133 joins covering 19,391 more states. Its [independent traversal](independent.log) agrees with the uncut search on 29,083 states and 3,910 interval scans. The remaining states fall under G and H.

The fixed group 13 plan now has 1,973 verified tasks out of 4,027. The common lower bound on cost remains 12. The upper bound for ν₂(n) and Erdős 1052 remain open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 344 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 433 declarations including 417 theorem declarations with one compiler-generated partial recursion helper omitted. Every theorem was replayed.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Rosa53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-poppy53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
