# The charge at 11 is at most five when the odd cost is thirteen

Take `D : FiveNoFive.Data n S` with `17 ≤ padicValNat 2 n` and `oddCost S (sourceForest n S 2) = 13`. Write T for `sourceForest n S 2`. The [bound](Senna53Bound.lean) `snn_complete` gives

```lean
charge T 11 ≤ 5
```

At equality, [snn_equality](Senna53Complete.lean) proves that the exponent of 11 in n is divisible by four. The charges at 11, 17, 19, 53 and 79 are (5, 3, 2, 0, 3), the dyadic index is 57 and the entire set `lotChosen n S` is

    7, 31, 37, 43, 67, 127, 151, 157, 271, 631, 967, 1087, 8191, 10111.

This identifies the selected keys only. There may be forest vertices outside the finite key list.

## Proof

1. The [low classification](../2026-12-28-selago53/README.md) gives charge at most two when the exponent of 11 is two.
2. On the high branch, the [interval proof](Senna53Tail.lean) covers every vector with first charge at least four. Its 31 decisions use the common high table on indices 784 through 2548. Four groups remain possible, with just one vector at charge five.
3. That vector forces all fourteen keys above. Every possible extra key except 241 would exceed at least one charge because of a prime power dividing the shifted product. Adding 241 would contradict the outside inequality.

The independent count for this range gives 715 vectors, 417 passing the initial test and 59 assignments in the four remaining groups. The other high-branch intervals still need coverage. The existence of a cost-thirteen case remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 43 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 95 declarations including 89 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Selago53Complete` and its dependencies on `LEAN_PATH`. Both modes of the [arithmetic check](check.py) read the pinned tables and prices in the adjacent `2026-12-28-selago53` directory. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
