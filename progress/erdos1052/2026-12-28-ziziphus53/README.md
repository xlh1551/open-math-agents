# A second denominator test bounds the shifted powers at index sixty

Assume FiveNoFive.Data n S, e = padicValNat 2 n ≥ 17, binary odd cost 13 and kdnM n S = 60. Let T be the product of s^νₛ(n) + 1 over the five repeated bases 11, 17, 19, 53 and 79. The theorem [zzp_complete](Ziziphus53Complete.lean) proves **T ≤ 2^511705088**, improving the exponent 3,741,319,168 from [Zinnia53](../2026-12-28-zinnia53/README.md). Under the first three hypotheses zzp_raise gives index at least 61 whenever T exceeds this bound. Index sixty remains open.

## Two cutoffs

Write z(p) = p/(p+1), U = 11·17⁶·19²·53³·79 / 2⁶⁰ and δ = 1+2⁻⁵⁰⁰. The first ten ordinary outside primes are forced by [Trifolium53](../2026-12-28-trifolium53/README.md). They leave 38 units of cost and at most 37 further primes. After these ten the denominator B of U divided by their product of z(p) has 119 bits.

Suppose T exceeds the claimed bound. Since B·(2²¹)¹⁷ ≤ 2⁴⁷⁶ and 481·2²⁰ ≤ 511,705,088, Zinnia53 forces at least 21 further primes at or above 2²¹. Put these slots aside and consider the [46 optional primes](Ziziphus53Catalogue.lean) below 58,000. At most seventeen units of cost remain for this selection. Each chosen p costs ν₂(p+1) and needs each of its listed children available. The [transition proof](Ziziphus53Split.lean) uses the unique parent of each child.

At each step the [lower bound](Ziziphus53Price.lean) uses the Nemesia53 suffix table and the factor z(2²¹)²¹. The old numerical factor z(2²⁸)¹¹ in that table is at most one. Keeping it weakens the estimate slightly and allows the table to work unchanged. The [search](Ziziphus53Search.lean) rejects a prefix when its selected ratio is at most U or the lower bound for the completed ratio exceeds Uδ.

For the remaining selections let r be the selected ratio, v/u the reduced fraction U/r and j the remaining cost including the reserved slots. The [second test](Ziziphus53Tier.lean) uses the identity 244·2²¹ = 511,705,088. It chooses a positive radius R with u·R^max(j−21,0) ≤ 2²³⁹. The variable height theorem then forces at least 22 further primes at or above R.

* In 29 cases j ≤ 21, contradicting the count.
* In 20 cases R ≥ 58,000 and the lower bound (1−(j−22)/58001)·(1−22/R) exceeds (v/u)δ.

The [kernel decision](Ziziphus53Test.lean) checks the whole search with these two cutoffs. All powers with hundreds of millions of bits are handled symbolically.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) reconstructs the filtered catalogue by a prime sieve and trial division, compares 2,397 integer lower bounds with exact rational minima and visits 1,807 states. It obtains 49 distinct terminal selections and verifies the count and ratio exclusions using exact fractions. See the [log](independent.log).

Seven modules report twenty theorems. Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with Zinnia53Complete and its dependencies on `LEAN_PATH`. Both modes need the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 tables for the independent calculation.

The [kernel replay](kernel.log) checked 54 declarations including 42 theorem declarations. It excluded only the compiler’s partial implementation of `zzpRun`. Every theorem and the logical definition were checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
