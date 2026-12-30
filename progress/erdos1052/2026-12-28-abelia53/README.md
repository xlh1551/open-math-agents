# At most 22 ordinary outside roots at index sixty

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. An ordinary outside prime q is a root if it divides s^νₛ(n) + 1 for some repeated base s ∈ S. The theorem [abl_complete](Abelia53Complete.lean) bounds the number of these roots by **22**. Index sixty remains open.

## Reserving room for large primes

The stronger intermediate result abl_large bounds **all** ordinary outside primes at least 2²⁴ by 22. Suppose there are at least 23. The [ten required primes](../2026-12-28-trifolium53/README.md) are smaller than 2,887 and leave 38 units of cost. Each reserved prime costs at least one unit, leaving at most 15 for the optional primes below 58,000.

The [Ziziphus53 search](../2026-12-28-ziziphus53/Ziziphus53Search.lean) checks the 46 optional primes. For each reserved prime q, the factor q/(q+1) is at least 2²⁴/(2²⁴+1). Combining all 23 factors with the lower bound for each remaining suffix rules out every branch before the end of the list. The theorem abl_test checks this with a finish function that always returns false. The soundness theorem zzp_reached would require that function to return true, a contradiction. The search needs no extra hypothesis on the size of the shifted powers.

[Yew53](../2026-12-28-yew53/Yew53Complete.lean) places every ordinary outside root strictly above 2²⁴. Taking the subset gives the root count. The ordinary forest uses @tctx’s reachability construction from Left to Solve PR #72340.

## Verification

The [independent calculation](check.py) reconstructs the 56 admissible rows by sieving and factoring, checks 2,397 integer lower bounds against exact rational minima, and visits 28 search states. All 14 terminal branches fail the upper ratio test. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Ziziphus53Complete` and its dependencies on `LEAN_PATH`. Both modes use the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 tables for the independent calculation.

The [kernel replay](kernel.log) checked 4 declarations including 4 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

