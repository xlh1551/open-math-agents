# At least 60 distinct prime divisors at index 60

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. The [count theorem](Trigonella53Complete.lean) `tgn_complete` gives at least 33 ordinary primes in `kdnOutside n S false` and at least 60 distinct prime divisors of `n`. If either count is smaller, `tgn_raise` raises the index lower bound to 61. Larger counts at index 60 and the case of cost thirteen remain open.

The [outside argument](Trigonella53Count.lean) starts with the ten forced primes in [Trifolium53](../2026-12-28-trifolium53/README.md). Suppose at most 21 more remain. The reduced target after those ten has a 119-bit denominator. Even after multiplying by nine factors of size at most 2^28, the result is at most 2^377. Kerria53 forces at least 13 of the remaining primes to be at least 2^28.

Thus at most eight additional primes can lie below 9,600. There are just thirteen candidates. Each [integer test](Trigonella53Gap.lean) uses the exact ratio for the chosen subset of size m, allowing 8 − m more factors at the 9,600 cutoff and 13 at the 2^28 cutoff. The lower test needs strict inequality. The upper test includes the factor 1 + 2^−500. Every subset of size at most eight fails at least one of these two tests.

The [parity calculation](Trigonella53Parity.lean) raises the outside count from 32 to 33. In the normalized balance each outside prime power is 1 modulo 3. Every shifted power is therefore −1 modulo 3. Both the support product and 2^60 are 1 modulo 3, so the full outside count is even. Removing the five repeated odd bases leaves an odd number of ordinary primes.

The [binary argument](Trigonella53Primes.lean) combines the fourteen selected keys with Clover's forced ordinary primes. All forced Clover primes lie below the outside cutoff and outside the ten-prime list. Adding 2 and 3 gives twenty distinct primes. Neither of the two distinct prime factors furnished by the Arnica descent can occur on that list. This gives at least 22 binary primes including 2, disjoint from the five repeated odd bases and the 33 ordinary outside primes.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains five modules with 19 named theorem reports. The [independent calculation](check.py) checks the denominator cap, all [subset counts and ratios](independent.log) with rational arithmetic, and the exclusions at the descended index by modular exponentiation.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Trifolium53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Clover, Kerria53, Thymus53, Tilia53 and Trifolium53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 47 declarations including 43 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
