# A binary forest inequality with the selected charges removed

For Erdős 1052 on support S = {11,17,19,53,79}, this package proves a bound for **any** selected subset E of the terminals of a closed forest W. The bound keeps the charge of E separate. This permits exactly the same E to be used in the [outside inequality](../2026-12-28-laurel53/README.md). The construction of the binary forest follows @tctx in Left to Solve PR #72340.

## Statement

Assume `FiveNoFive.Data n S` and `chrClosed n S W`. Suppose W ⊆ T and E ⊆ L, where L is the set of terminals of W. For s in S write hₛ(X) = ∑_{q∈X} νₛ(q+1). Use the following factors.

* The rates aₛ are 1 + tₛ/10⁶ with t = (28,25,25,3,3) in the order above.
* The [coefficient function](Lilac53Data.lean) c has 168 listed entries in millionths and defaults to 1. Write y(q) = (q − c(q))/(q+1).
* Put d(q) = ∏_{s∈S} aₛ^νₛ(q+1) and R(W) = ∏_{q∈W} q/(q+1).

[The theorem](Lilac53Complete.lean) `llp_complete` gives

    ∏_{q∈E} y(q) · ∏_{q∈L∖E} (y(q) d(q))
        ≤ R(W) · ∏_{s∈S} aₛ^(hₛ(T)−hₛ(E)).

This applies without an upper bound on the odd cost. The proof first prices the nonterminal shifts, then includes the unselected terminals. The shift product over W ∖ E is bounded by that over T ∖ E because every d(q) is at least 1.

## Local comparisons

For a parent r with one ordinary child q, factor r+1 = qk. [The smooth multiplier reduction](Lilac53Smooth.lean) leaves 28 possible k below 2,000 when q is listed. [The row test](Lilac53Rows.lean) and [the price proof](Lilac53Price.lean) need only one copy of each rate whose label divides k. The 4,704 tests split into 4,113 comparisons at the default coefficient, 501 exclusions by a proper divisor, and 90 comparisons using the table. There are 801 prime parent occurrences among all tests.

For two or more children, [the pair proof](Lilac53Pair.lean) reduces to the 300 unordered pairs of listed keys below 1,000. The pair 43, 73 uses the exact price of 6277 at its smallest possible parent.

This argument leaves a product over L ∖ E. To reach the finite inequalities in the [numerical search](../2026-12-28-cost12/README.md), the next step is to select a specific E and bound that remaining product. The search itself also requires certification. The uniform odd cost bound remains 12.

## Verification

The [fraction check](check.py) includes a copy of the 163 primary Eyebright coefficients, parses the five extra entries and checks both kinds of local comparison. The complete table was compared with the numerical inputs. The [audit](audit.py) checks 28 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) checked 77 declarations including 57 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Laurel53Complete` and its dependencies on `LEAN_PATH`. The local runs used compact earlier proofs and repeated the new build and kernel replay from the unpacked archive.
