# Certified tables for the two cost-12 searches

For Erdős 1052 on S = {11,17,19,53,79}, the search tests two lists of paid keys. The low branch has ν₁₁(n) = 2. [`msw_complete`](Meadowsweet53Complete.lean) proves that the [29 low and 36 high rows](Meadowsweet53Data.lean) meet the entire table hypothesis of [the coverage checker](../2026-12-28-matthiola53/README.md).

Each row gives a prime q, its outside weight w, the five exponents of the support primes in q+1, the binary credit c, and two products for the suffix beginning at q. The products use min(1,c) and min(1,c/w) respectively.

* [Base checks](Meadowsweet53Base.lean) establish the key order, the individual factors and each exponent by divisibility at that exponent and failure at the next one.
* [Adjacent rows](Meadowsweet53Links.lean) satisfy two exact fraction identities. An extra row represents the two empty products, each equal to one.
* [Induction over the list](Meadowsweet53Complete.lean) turns those local identities into the required bounds for every suffix. The length check prevents the pairing of rows and keys from silently dropping any entry.

The free choices, vector enumeration and coverage decisions are still required. Ruling out the compatible outside forests is a further step. The uniform lower bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [generator](generate.py) recreates the Lean data file byte for byte. The independent check computes all 325 exponents directly from q+1 and evaluates each suffix product separately. All 260 reduced fractions match. The [standalone check](check.py) reads pinned inputs from the adjacent [numerical archive](../2026-12-28-cost12/README.md). No Lean proof depends on Python results.

The [audit](audit.py) checked 9 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 50 declarations including 27 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Matthiola53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
