# The first ten ordinary outside primes at index 60

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. [Torilis53](../2026-12-28-torilis53/README.md) gives the high branch. The [prefix theorem](Trifolium53Complete.lean) `trf_complete` identifies all members of `kdnOutside n S false` below 2,887. They are

    151, 241, 373, 577, 631, 967, 1153, 1291, 1801, 1933.

Between 2,887 and 9,599 inclusive, the only possible additional entries are

    2887, 3001, 3343, 4027, 4597, 4663, 4831, 5167, 5323, 5737, 7207, 8053, 9157.

The [outside table](Trifolium53Rows.lean) is filtered using the fixed high Selago mask 50[2]. Each of the first ten primes would yield an enlarged disjoint mask if it were absent from the outside forest. This use of disjointness carries no assumption that an absent outside prime belongs to the binary mask.

The ten omissions are rejected together, using 29 paths across five batches, the base-two Fermat filter and fuel six. In particular `trf_raise` gives a lower bound of 61 if even one of the ten is missing. The possibility of the full prefix, the endpoint 60 and cost thirteen remains open.

The [independent calculation](check.py) reconstructs the two ranges, verifies the path projections and joins, and checks the omissions separately as well as jointly. The [joint search](independent.log) visits 23,299 prefix nodes and 2,312 leaves, with 3,688 continuation states, 565 scans and 82,457 products.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains seven modules with 18 named theorem reports.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Torilis53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Selago53, Statice53, Myrtle53, Swertia53, Thymus53 and Tilia53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 37 declarations including 32 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
