# A coverage criterion for the divisor-count bound at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. The repeated prime bases are 11, 17, 19, 53 and 79. Let B be the sum over those bases of the divisor counts of the odd parts of their exponents in n.

[anx_complete](Anagallis53Complete.lean) proves **B ≤ 17 assuming `anxCover 18 (2^107) 5 13`**. That remaining hypothesis asks for successful search pieces covering every possible early numerator, terminal numerator, remaining count and five-step path. This package proves the implication. Establishing the coverage hypothesis remains open. The unconditional bound under the four starting assumptions is still 18.

## How a covering family would suffice

* [Search and invariant](Anagallis53Search.lean). If the next minimum is below R, removing it keeps all ordinary outside primes at least R. The number of these primes is tracked independently of the root count.
* [Early selection](Anagallis53Early.lean) and [initial state](Anagallis53Prefix.lean). Every genuine solution with at least K such primes has a common numerator at a chosen depth and a common state at the end of the catalogue. The state precedes the choice of any search piece. This permits overlapping pieces.
* [Interval](Anagallis53Interval.lean). The shift of the least remaining prime is bounded using both the total number of remaining primes and the lower bound R for K of them.
* [Ordered traversal](Anagallis53Ordered.lean). Following the actual minima gives a path no successful search can admit. An exhausted search returns false. A nonempty interval can pass only when its upper endpoint is below R. The direct product enumeration covers the true shift at each step.
* [Conclusion](Anagallis53Complete.lean). A complete cover contradicts such a path. At K = 18 and R = 2^107 this would give at most 17 ordinary outside primes at least R. The injection from [Ambrosia53](../2026-12-28-ambrosia53/README.md) then gives the bound on B. Smaller roots could still bring the total root count to 18.

## Verification

The [independent arithmetic check](check.py) uses the catalogue and product enumeration from Alisma53. For the unsplit traversal it checks the exact integer and rational computations over 48,423 visits, 5,540 remaining-count trials and 815,850 products. All 12,120 surviving transitions terminate within five steps. The [log](independent.log) tests the numerical search separately from the formal coverage obligation.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` among the pinned releases. With Ambrosia53Complete and its dependencies already built, use `PREBUILT=1 bash verify.sh`. Keep the pinned predecessor sources available for the arithmetic check.

The [audit](audit.py) checks 9 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 43 declarations including 27 theorem declarations. It excluded only the two compiler-generated partial implementations of anxNode and anxFront. Both logical definitions and all theorems were checked. A fresh archive build reproduced the reports and kernel replay.
