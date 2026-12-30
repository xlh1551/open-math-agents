# At most 21 ordinary outside roots at index sixty

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. An ordinary outside root divides s^νₛ(n) + 1 for some repeated base s. We sharpen the [bound of 22](../2026-12-28-abelia53/README.md) to **21** for the roots. Ordinary outside primes that are not roots may occur as well. Index sixty remains open.

The [final module](Acer53Complete.lean) combines this result with [Acanthus53](../2026-12-28-acanthus53/README.md). The sum of the divisor counts of the odd parts of the five exponents is at most 21. Under the first three hypotheses, a larger sum forces the index to be at least 61.

## The last three selections

Suppose there are at least 22 roots. [Yew53](../2026-12-28-yew53/README.md) puts each above 2²⁴. Reserving 22 slots in the [Ziziphus53 search](../2026-12-28-ziziphus53/Ziziphus53Search.lean) leaves at most 16 units beyond the ten mandatory primes for optional primes below 58,000. Only three selections survive the ratio tests.

For each selection Y write x = ∏ p and y = ∏ (p+1) over p in Y. Let H contain all remaining outside bases, including the five repeated ones. For p in H write Pₚ = p^νₚ(n). With M = 11·17⁶·19²·53³·79, the [balance equation](Acer53Balance.lean) becomes

    M y ∏ (Pₚ + 1) = 2⁶⁰ x ∏ Pₚ.

If j units remain after paying for Y, then 27 ≤ |H| ≤ 5+j. The three selections have j equal to 22 or 23. Also 2³² divides y in all three.

* If |H| = 27, the five repeated bases and 22 roots account for all of H. Every Pₚ is 1 modulo 48. Dividing each shifted power by two gives 1 modulo 24. Cancel 2⁵⁹ in the equation and reduce modulo 24 to obtain M(y/2³²) ≡ 2x.
* If |H| = 28, then j = 23. Every Pₚ is 1 modulo 3. Reducing the original equation gives My·2²⁸ ≡ 2⁶⁰x modulo 3.

The table shows the left and right residues of the required equalities. Each possible size of H gives a contradiction.

| Remaining cost j | Last optional prime | For 27 bases, modulo 24 | For 28 bases, modulo 3 |
|---:|---:|---:|---:|
| 23 | 9,157 | 23 ≠ 2 | 2 ≠ 1 |
| 22 | 57,037 | 10 ≠ 2 | impossible by cost |
| 22 | 23,977 | 14 ≠ 2 | impossible by cost |

## Verification

The ordinary forest uses @tctx’s reachability construction from Left to Solve PR #72340. The [independent calculation](check.py) reconstructs all 56 filtered rows and checks 2,397 lower bounds against exact rational minima. It visits 265 states, with 10 lower cuts, 64 upper cuts and [three terminal selections](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Acanthus53Complete` and its dependencies on `LEAN_PATH`. Both modes use the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 tables for the independent calculation.

The [kernel replay](kernel.log) checked 23 declarations including 21 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

