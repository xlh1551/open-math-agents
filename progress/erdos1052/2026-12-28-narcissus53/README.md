# Eleven large outside primes and a bound for every cutoff

In the cost-12 case of Erdős 1052 on S = {11,17,19,53,79}, assume `FiveNoFive.Data n S` and ν₂(n) ≥ 17. The low branch has ν₁₁(n) = 2. The [classification](../2026-12-28-monarda53/README.md) confines the vector to 22 groups. All have dyadic index m ≤ 66.

[`nrx_reserve`](Narcissus53Reserve.lean) proves that **at least eleven outside primes are at least 2²⁸**. This uses the denominator estimate with 66 + 28(66 − 5 − 10) = 1,494. These primes are outside the small catalogue for every cutoff L ≤ 58,000.

## What follows in Lean

Let W be the outside primes below L, and let c be the sum over W of the 2-adic valuations of p+1. Write r = ∏_{p∈W} p/(p+1), and use [the target U](Narcissus53Bound.lean) for the actual vector and branch. Let d be m − 22 in the low branch and m − 16 otherwise. [`nrx_complete`](Narcissus53Complete.lean) gives one group and a compatible exclusion set for the whole forest. For every such L it gives coverage by the truncated [filtered catalogue](../2026-12-28-myrtle53/README.md), together with

    c ≤ d
    U < r
    r · (L/(L+1))^(d−c) · (2^28/(2^28+1))^11 ≤ U · (1+2^(-500)).

## Numerical continuation at L = 22,000

[The trial](trial.cpp) adapts the [earlier search](../2026-12-28-cost12/cost12-adaptive.cpp). It reserves eleven large primes, reduces each ratio by its gcd, tests generated candidates for small divisors through 47 and applies the base-2 Fermat test. Composite numbers passing the tests can add work. Every eligible prime passes them.

The [log](trial.log) has one line per group. Its columns are group number, low flag, m, catalogue size, reserved slots, prefix visits, completed prefixes, interval calls, product-generation calls, unresolved cases and aborts. Across all 22 groups there were 901,612 visits, 72,030 completed prefixes, 308,086 interval calls and 17,425,222 product-generation calls. No case remained open in this trial. The independent Python calculation uses exact fractions for the prefix bounds and reproduces each group's visit and leaf counts.

These numerical results do not establish a contradiction in Lean. The exhaustive outside search still needs a proof of coverage and certified decisions. The uniform lower bound remains 12.

To reproduce the numerical run, use `bash trial.sh` with GNU C++17, GMP and Python 3.11 or newer. It reads the actual recorded sets from the Lean data files and compares all output lines with the log. Keep the sibling directories `2026-12-28-mimosa53` and `2026-12-28-myrtle53` available even in prebuilt mode.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent check](check.py) uses the pinned Mimosa53 and Myrtle53 modules to reconstruct each prefix search. It checks the adaptive totals against the saved log. No Lean proof depends on Python results.

The [audit](audit.py) checked 11 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 27 declarations including 20 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Myrtle53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
