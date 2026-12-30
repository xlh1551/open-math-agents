# Initial interval for the full binary forest at index sixty

Assume FiveNoFive.Data n S, e = padicValNat 2 n ≥ 17, oddCost S (sourceForest n S 2) = 13 and kdnM n S = 60. Let H be the binary anchor forest. By [Trigonella53](../2026-12-28-trigonella53/README.md) it includes all eighteen vertices of K = clvForced ∪ tlxU.toFinset. Write W = H ∖ K and R for the product of q/(q+1) over a vertex set.

The theorem [wmw_complete](Wormwood53Complete.lean) gives a single initial interval and factor pool for W. With δ = 1 + 2⁻⁵⁵ the interval is

    1/δ ≤ P R(W) ≤ δ,
    P = 3 · 11 · 17⁶ · 19² · 53³ · 79 · R(K) / 2⁶¹.

Every remaining vertex is outside K. The binary primes include at least |W| + 20 distinct primes, counting 2, 3 and K separately. A lower bound on |W| still requires an exclusion argument.

## Available factors

[The support budget](Wormwood53Budget.lean) leaves at most one use each of 17 and 53 in the remaining shifts. This calculation keeps the optional key 13567 in W whenever present. Four ordinary primes have already been spent, since 7 divides 14, 13 divides 104, 31 divides 62 and 37 divides 74. These shifts belong to fixed vertices 13, 103, 61 and 73. The [initial pool](Wormwood53Room.lean) therefore contains the other fourteen vertices of K and the two spare labels. Every odd prime in the remaining shifts belongs to W or this pool and occurs at most once.

By [Woodruff53](../2026-12-28-woodruff53/README.md) the exceptional root r has r ≡ 3 modulo 8 and spends at least one of 17 and 53. It lies in W because no fixed vertex divides the binary seed. Any q in W with 901 dividing q+1 must spend that same label, [forcing q = r](Wormwood53Special.lean). This gives an extra test for the search.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) reconstructs the spent primes, support charges, pool and exact normalized product. The transfer to H is proved in Lean. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Woodruff53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Tilia53 package.

The [kernel replay](kernel.log) checked 19 declarations including 14 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
