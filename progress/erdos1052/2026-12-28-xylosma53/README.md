# At least 82 distinct prime factors at index sixty

Assume FiveNoFive.Data n S, e = padicValNat 2 n ≥ 17, oddCost S (sourceForest n S 2) = 13 and kdnM n S = 60. The theorem [xyl_complete](Xylosma53Complete.lean) proves

* at least 24 residual ordinary vertices in the anchor forest after removing the eighteen fixed ones,
* at least 44 primes on the binary side, including 2 and 3,
* at least 82 distinct prime factors of n.

The contrapositive xyl_raise gives kdnM n S ≥ 61 under the first three assumptions if either the binary count is below 44 or the total count is below 82. The index-sixty case remains open.

## Exclusion through 22 vertices

The [assembled theorem](Xylosma53Test.lean) checks the cardinality search from [Xanthium53](../2026-12-28-xanthium53/README.md) with cap 22 and the exact initial state from [Wormwood53](../2026-12-28-wormwood53/README.md). A successful check implies strictly more than 22 residual vertices.

The test is divided into seven kernel decisions to limit memory. Two full subtrees close at depth 16. The other five decisions use a previously checked continuation only when all five inputs agree, including the exact order of the available factors. The [monotonicity proof](Xylosma53Mono.lean) propagates successful visits through doubling and subset enumeration. The [assembly lemma](Xylosma53Cut.lean) therefore gives the original test from each partial decision and its checked continuations.

## Parity

Write T for the binary source forest and H = T ∖ {3}. Put Q = (2ᵉ+1)/3 and M = 11 · 17⁶ · 19² · 53³ · 79. The [seed balance](Xylosma53Balance.lean) after cancellation of 3 gives

    Q · 4 · ∏ (q+1) = 2ʲ · M · ∏ q,

where both products range over H and j = e + 1 − 60. Every prime factor of the squarefree number Q is one modulo three. So are M, 2ʲ since j is even, and every q in H. Each shift q+1 contributes minus one modulo three. Hence [the cardinality of H is even](Xylosma53Parity.lean). Removing eighteen fixed vertices preserves parity, so more than 22 implies at least 24.

Counting 2 and 3 gives the binary bound. The complementary side contains at least 33 ordinary primes by [Trigonella53](../2026-12-28-trigonella53/README.md) and five repeated primes. These contributions are disjoint.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) uses exact rational arithmetic, flat lists of subset products, and trial division. It visits 2,198 prefixes and 10,120 candidates. The payment filter discards 248, and base-five Fermat agrees with trial division on all 687 distinct candidates left. It also verifies all seven initial states, including pool order. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Xanthium53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 69 declarations including 54 theorem declarations. It excluded the compiler-generated recursion helper for `xylRun`. Every theorem was checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
