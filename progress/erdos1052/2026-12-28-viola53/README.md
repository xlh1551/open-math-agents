# Excluding a prime cube at index sixty

Suppose `FiveNoFive.Data n S`, e = `padicValNat 2 n` ≥ 17, binary odd cost 13 and `kdnM n S = 60`. The [conclusion](Viola53Complete.lean) `vla_complete` gives

    e = p or e = p²,   p prime,   p ≥ 163,   p ≡ 1 mod 6.

[Veronica53](../2026-12-28-veronica53/README.md) gives the prime bound and allows exponents up to three. The new proof excludes a cube. Primes and prime squares remain open.

## Five possible chains

For e = p³ the restricted forests at p, p² and p³ have strictly increasing states. From the lists in [Verbena53](../2026-12-28-verbena53/README.md) only the selection including 13567 admits such chains. The residual label is 17 throughout. Write X for the selected vertices in a restricted forest, M for 17 times the product of odd parts of q+1 over X, and T = 2^j / (3 M).

| State | X | M | j |
|---|---|---:|---:|
| A | 43, 2311, 13567 | 2864279 | 23 |
| B | 127, 271, 1087, 2311, 8191 | 1419857 | 22 |
| C | 31, 67, 127, 157, 211, 271, 1087, 2311, 8191 | 101064001403 | 38 |

The [tables](Viola53Tables.lean) show that a chain starts at A or goes from B to C. The [balance argument](Viola53Band.lean) proves T ≤ r ≤ β T for the forest ratio r, with β = 1.000011 · lotTail. The terminal price and r ≤ 1 identify the shift j in the table.

For B to C the [difference forest](Viola53Middle.lean) is closed and has no residual label. Its price times the lower bound at B exceeds the upper bound at C by over 56 parts per million. This excludes one chain.

## Forcing four parents

For A the price would exceed the upper bound if multiplied by g = 1.000041. To use this small margin, [reduce one child’s boost](Viola53Boost.lean) by the factor g. Provided the original boost is at least g, this is affordable unless some parent r of the child q satisfies

    llbY(r) · llbBoost(q) < g.

[The price comparison](Viola53Price.lean) therefore forces such a parent. Every vertex except 43 is larger than 1700, so a parent with two distinct children has r+1 ≥ 146200. That is too large in the four tests. For a single child the small multiplier (r+1)/q lies in a list of 28 values. [The parent argument](Viola53Parents.lean) eliminates composites and 6793, whose shift would need a residual label at 79. This forces 43 to have parent 5503 and gives the path from 2311 through 4621 and 9241 to 18481. The product of q/(q+1) over A and the four forced parents is already below T by more than one part per million. This excludes all four remaining chains.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Seven modules report nineteen named theorems. The [independent calculation](check.py) enumerates the five chains, checks the three shifts and four strict comparisons by exact rational arithmetic, and reconstructs all 112 short multiplier tests. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Veronica53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Eyebright, Lilac53, Lotus53 and Verbena53 releases.

The [kernel replay](kernel.log) checked 67 declarations including 56 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
