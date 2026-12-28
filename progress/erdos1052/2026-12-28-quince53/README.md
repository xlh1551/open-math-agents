# Six further forced primes when 631 is outside

Assume `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and binary odd cost 12. Write O for `kdnOutside n S false`. [Protea53](../2026-12-28-protea53/README.md) proves that the elements of O below 1,214 are either the eight common primes together with 607 and 1213 (case A) or the same eight together with 631 (case C).

In case C, [the final theorem](Quince53Complete.lean) forces **1291, 1801, 1933, 2311, 2887 and 3001** into O. Put

    F = {37, 43, 73, 241, 373, 577, 631, 967, 1153, 1291, 1801, 1933, 2311, 2887, 3001}.

There are two remaining possibilities in C. The cutoff in each row is exclusive.

| Case | Cutoff | Exact elements of O below the cutoff | Open task | Starting states |
|---|---:|---|---:|---:|
| D | 3,391 | F together with 3343 | 3237 | 4,966 |
| E | 4,663 | F together with 4027, 4597 and 4621 | 3877 | 6,904 |

Thus omitting 3343 also excludes 3391. The [prefix proof](Quince53Prefix.lean) recovers each exact set from the running ratio and the remaining rows. The decision modules [M001](Quince53M001.lean), [M002](Quince53M002.lean) and [Paths](Quince53Paths.lean) eliminate 13 other branches by 63 path decisions and 50 joins. The [independent check](check.py) verifies the partition with multiplicities. It assigns 10,798 of the 22,668 starting states in C to the eliminated branches. See the [log](independent.log).

The named result `qnc_cases` pairs each of A, D and E with the failure of its own decision. By `qnc_pending`, verifying tasks 2750, 3237 and 3877 would exclude the row. The fixed plan now contains 852 verified tasks out of 4,027. The common cost lower bound remains 12 and Erdős 1052 remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 134 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 169 declarations including 161 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Pyrethrum53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
