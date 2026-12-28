# Low starts at index 61

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. The [conclusion](Torilis53Complete.lean) `trx_complete` gives

* If the exponent of 11 in n equals two then `61 ≤ kdnM n S`.
* If `kdnM n S = 60` then the exponent of 11 is divisible by four and the charges at 11, 17, 19, 53 and 79 are (1, 6, 2, 3, 1). The selected set is the original high mask 50[2] or that mask with 13567 added.

The high case at 60 and cost thirteen remain open.

## The binary comparison

[Tilia53](../2026-12-28-tilia53/README.md) showed that at 60 the low selected set equals the 13 keys of mask 23[75]. Its shifted product spends every support charge except one at 17. The [descended supplier](Torilis53Supplier.lean) r lies outside the Lotus keys and has residue three modulo eight. It must use this last factor of 17. The [budget argument](Torilis53Budget.lean) also shows that r has an ordinary child. Otherwise its shift would equal 68 and r would be the Lotus key 67.

In [Lilac's binary comparison](../2026-12-28-lilac53/README.md), a remaining factor of 17 allows a multiplier of 1.000025. We can use 1.000018 at the supplier and one at all other nonterminals. The [finite checks](Torilis53Price.lean) consider all 168 listed children and 28 single-child multipliers. For a supplier shift qk the divisibility and residue tests leave only k = 68 or 1292. Nine local price comparisons fail. Eight give composite parents. The ninth gives 82483. The descended prime index must be at least 13, congruent to one modulo six and a divisor of 82482 = 6 × 59 × 233. No prime satisfies these requirements.

The [forest proof](Torilis53Forest.lean) uses the new comparison at the supplier, the original Lilac bound elsewhere and the Lotus series for the remaining free terminals. The resulting upper bound is strictly below the required lower bound. The [independent calculation](check.py) checks the finite data and prints the [exact rational difference](independent.log).

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains five modules with 20 named theorem reports.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Tilia53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Eyebright, Lilac53, Lotus53, Selago53, Thymus53 and Tilia53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 43 declarations including 41 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
