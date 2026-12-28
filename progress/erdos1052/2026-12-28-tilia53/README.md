# Two masks and at most three selected sets at index 60

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. [Thymus53](../2026-12-28-thymus53/README.md) gave five possible masks. The [selection theorem](Tilia53Complete.lean) `tlx_select` reduces them to one original Selago53 mask per branch. The theorem `tlx_complete` also bounds the full set `lotChosen n S`.

| Exponent of 11 in n | Group and mask | Required keys | Possible additional keys |
|---|---|---|---|
| Two | Low 23, mask 75 | 7, 37, 127, 151, 157, 211, 271, 607, 631, 1087, 2311, 5167, 8191 | None |
| Different from two | High 50, mask 2 | 7, 31, 37, 43, 67, 127, 157, 211, 271, 607, 1087, 2311, 3391, 8191 | 13567 only |

Both branches therefore require 7, 37, 127, 157, 211, 271, 607, 1087, 2311 and 8191. Feasibility of the listed sets, index 60 and cost thirteen remains open.

The [row check](Tilia53Rows.lean) partitions the five original masks. Low mask 27 was verified over 38 paths and low masks 28 and 44 together over 34 paths. Both searches use the base-two Fermat filter with fuel six and seven batches per family. The extra exclusion of 31 on low is applied only to the outside set. The proof checks equality of the ordered catalogues including their child lists.

Mask membership alone gives a lower bound on the selected set. For the upper bound the proof checks every additional available key. The required low mask leaves only a factor of 17 in the five support charges. The high mask leaves 17 and 53. Each additional key outside the bounds in the table would either exceed a support charge or leave no factor for the [descended supplier](../2026-12-28-teucrium53/README.md). The product argument uses containment in the binary source forest.

The [independent calculation](check.py) reads the pinned sibling inputs and the Lean modules. It verifies the partitions, all path projections and joins, and the upper bounds on extra keys. The [log](independent.log) records 19,084 prefix visits, 2,210 leaves, 7,334 continuation states, 2,066 scans and 467,865 products.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains 17 modules with 32 named theorem reports.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Thymus53Complete` and its dependencies on `LEAN_PATH`. Both modes of the independent calculation need the adjacent Selago53, Statice53, Myrtle53, Swertia53, Thymus53, Lotus53 and Lavender53 releases.

The [kernel replay](kernel.log) checked 68 declarations including 59 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
