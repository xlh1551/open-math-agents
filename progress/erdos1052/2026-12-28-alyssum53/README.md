# Reducing the proposed bound of 18 roots to fifteen finite checks and two tables

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, oddCost S (sourceForest n S 2) = 13 and kdnM n S = 60. The five repeated primes are 11, 17, 19, 53 and 79. [Ajuga53](../2026-12-28-ajuga53/README.md) proves at most 19 ordinary outside roots in this case.

The [three corollaries](Alyssum53Complete.lean) keep two table certificates and all fifteen search decisions as explicit hypotheses. Given those proofs, aly_roots bounds the number of ordinary outside roots by 18. Then aly_complete bounds the sum of divisor counts of the odd parts of the five exponents by 18. Under the same data, valuation and cost assumptions, aly_raise gives kdnM n S ≥ 61 if that sum exceeds 18. **The two certificates and fifteen decisions remain to be proved.**

## How the pieces cover the search

The [preceding theorem](../2026-12-28-alisma53/README.md) follows a sequence of least remaining primes under the contrary assumption that there are at least 19 roots. The [partition proof](Alyssum53Route.lean) chooses a piece for any starting state and path. It works for arbitrary bucket functions. For this application we use six ordered steps.

* Except at three specified pairs of prefix numerator x and remaining count h, take one of four pieces by dividing x by 807 and reducing the quotient modulo 4.
* At a specified pair, when the first prime p differs from 2,166,721, take one of eight pieces by dividing p by 2,225 and reducing modulo 8.
* At a specified pair with p = 2,166,721, take one of three pieces by dividing the second prime q by 1,243 and reducing modulo 3.

The last four steps are unrestricted. The proof covers all states regardless of whether the three selected pairs occur in a genuine solution.

## Independent calculation

The [Python check](check.py) uses the pinned Alisma53 checker to run the fifteen searches separately. Their union agrees with the unrestricted search on all 43,339 admitted paths. The three pieces based on the second prime share one first step. All pieces close in that [calculation](independent.log). This supplies evidence for the finite checks, which still need Lean proofs.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Alisma53Complete` and its dependencies on `LEAN_PATH`. The arithmetic check uses the adjacent Alisma53, Thymus53, Tilia53, Trifolium53 and Myrtle53 releases.

The [kernel replay](kernel.log) checked 17 declarations including 9 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

