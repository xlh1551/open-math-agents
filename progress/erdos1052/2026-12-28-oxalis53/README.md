# Generating shifted primes beyond the catalogue

For Erdős 1052 consider S = {11,17,19,53,79} and the least prime p supplied by [Orris53](../2026-12-28-orris53/README.md). The bound on p+1 can exceed 58,000, which puts some cases beyond the [finite table](../2026-12-28-osmanthus53/README.md).

The theorem [`oxs_complete`](Oxalis53Complete.lean) proves that a successful product test reaches the pair (ν₂(p+1), p+1) for any genuine step satisfying the stated hypotheses. A caller can therefore reject a branch by ruling out all pairs visited by this test. This package establishes coverage and leaves the group count unchanged.

1. Write p+1 = 2^i w. The cost bound gives 1 ≤ i ≤ c. Every prime factor of the odd part w lies in the support or in the available list J. The square of an ordinary child cannot divide p+1.
2. Sort the allowed factors. The [scan](Oxalis53Scan.lean) stops when the next factor makes the current product exceed the upper bound. When it takes a factor, it retains that factor for reuse only if the factor belongs to S.
3. The [generator](Oxalis53Generate.lean) checks shifts x with lo < x ≤ top. Multiplying by another factor reduces the quotient still needed by at least a factor of two. Consequently floor(log₂ top)+1 steps suffice for every admissible shift. Exhausting the depth allowance returns failure.

The [independent check](check.py) compares the sorted scan, a separate expansion by subsets and powers, and direct division over 72 combinations of intervals, budgets and available sets. All three yield the same 977 pairs counting each test separately. They admit 2·11² and reject 2·7² when 7 is an ordinary child.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 8 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 42 declarations including 26 theorem declarations and omitted only the compiler-generated partial recursion helpers for `oxsScan` and `oxsGen`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Osmanthus53Complete` and its dependencies on `LEAN_PATH`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
