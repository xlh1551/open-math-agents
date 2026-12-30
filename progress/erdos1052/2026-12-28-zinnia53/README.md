# An upper bound for the five shifted powers at index sixty

Assume FiveNoFive.Data n S, e = padicValNat 2 n ≥ 17, binary odd cost 13 and kdnM n S = 60. The repeated odd bases are 11, 17, 19, 53 and 79. Put

    T = ∏[s ∈ S] (s^νₛ(n) + 1).

The theorem [znn_complete](Zinnia53Complete.lean) proves **T ≤ 2^3741319168**. The same module proves that at most 23 ordinary outside primes beyond the first ten can reach 2²³. The corollary znn_raise raises the index bound to 61 if T exceeds the displayed bound under the other three hypotheses. The result leaves index sixty open.

## A variable height

The [integer balance](Zinnia53Bound.lean) extends the argument of [Kerria53](../2026-12-28-kerria53/README.md) to a variable height C. If the retained ordinary set P has at most k members and the reduced denominator is B, the shifted product of the retained repeated bases is at most

    ((5+k) B)^(2^k).

At index sixty all five bases are retained. If T exceeds 2^C and at most j ordinary primes remain, the [cutoff theorem](Zinnia53Tail.lean) forces at least k+1 of them to be at least R whenever

    R > 0,   k ≤ 27,   B R^(j-k) ≤ 2^h,   (h+5) 2^k ≤ C.

Here j−k is natural subtraction. Moving at most j−k smaller primes into the coefficient multiplies B by at most R^(j-k).

## The ten forced primes

The ten outside primes from [Trifolium53](../2026-12-28-trifolium53/README.md) spend seventeen units of the 55 available, where q costs ν₂(q+1). The remaining count is odd by [Trigonella53](../2026-12-28-trigonella53/README.md), hence at most 37. The reduced denominator after the ten has 119 bits. Taking R = 2²³, k = 23 and h = 119 + 14·23 = 441 gives C = 446·2²³ = 3,741,319,168.

If 24 remaining primes reach R, at most fourteen units remain for all others. Put z(q) = q/(q+1) and r = z(9600). The [ratio bound](Zinnia53Price.lean) starts with r per unit and accounts for each possible loss at the thirteen candidates q below 9600 by a factor

    min(1, z(q) / r^ν₂(q+1)).

Applying all thirteen factors gives a lower bound for every subset. Multiplying by r^14, by z(R)^24 and by the ratio of the ten forced primes gives a value strictly above the permitted upper bound U(1+2⁻⁵⁰⁰), where U = 11·17⁶·19²·53³·79 / 2⁶⁰. The large powers of two in the final theorem are handled symbolically.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) reads the pinned tables from Thymus53 and Trifolium53 and compares every subset using exact fractions. Of the 8,192 subsets, 4,731 exceed the budget and the remaining 3,461 all exceed the ratio bound. The unique minimizing subset is 2887, 3001, 4027, 4597, 5737, 8053 and 9157. See the [log](independent.log).

Four modules report fourteen theorems. Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with Yew53Complete and its dependencies on `LEAN_PATH`. Both modes need the adjacent Thymus53 and Trifolium53 tables for the independent calculation.

The [kernel replay](kernel.log) checked 32 declarations including 31 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
