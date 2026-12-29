# Enumerating a least vertex at index sixty

[Viscaria53](../2026-12-28-viscaria53/README.md) gives seventeen possible initial rows. A row carries an available pool of primes, a known product and a narrow interval for the final product. This package verifies one step in the search for an ordinary forest completing a row.

## Shift enumeration

Let W be the remaining forest with least vertex m, and A the finite set represented by the pool. [Violet53](../2026-12-28-violet53/README.md) gives m+1 = 2ⁱ ∏ D for i ≥ 1 and D ⊆ A. If lo ≤ m ≤ hi, then 2 ∏ D ≤ hi+1. The [subset test](Wallflower53Subsets.lean) splits the list, multiplying used factors and retaining unspent factors. A product above hi+1 can be discarded. The [doubling test](Wallflower53Double.lean) tries successive powers of two for each retained product. It reports failure if 48 doublings do not take it past the endpoint.

The [filter](Wallflower53Filter.lean) requires m ≡ 1 modulo 6, excludes the fourteen mandatory keys and tests 5^(m−1) ≡ 1 modulo m. Six-bit modular powering follows Phlox53Power. Fermat's theorem ensures every eligible prime passes. Pseudoprimes simply require further checks.

## Coverage

The theorem [wlf_complete](Wallflower53Complete.lean) says that a successful run for an interval containing the true minimum must succeed on that minimum with a valid updated pool. Its continuation receives the minimum and the unspent list. Inserting the minimum into that list preserves readiness for W with m erased. The remaining vertices exceed m, and the product updates by m/(m+1). This local lemma leaves the recursion and the exclusion of individual rows to later proofs.

The kernel example broadens the interval for the eleventh pool to [1701,313968]. All four retained candidates are accepted under one continuation. Removing 4621 makes the test fail.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Four modules report eight theorems. The [independent checker](check.py) verifies 4095 modular powers, then compares unpruned subset enumeration with bounded splitting and doubling at all seventeen initial rows of Viscaria53. The two calculations agree on the unspent sets for all 99 candidates, of which 37 pass the base-five test. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Viscaria53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Viscaria53 package.

The [kernel replay](kernel.log) checked 46 declarations including 31 theorem declarations. It excluded two compiler-generated recursion helpers for `wlfPow` and `wlfDouble`. Every theorem was checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
