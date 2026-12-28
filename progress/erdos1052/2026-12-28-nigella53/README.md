# Two of the 22 cost-12 groups are impossible

The theorem [`ngl_complete`](Nigella53Complete.lean) is a Lean proof for Erdős 1052 under the assumptions `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17, binary odd cost 12 and **ν₁₁(n) = 2**. In the indicated order of the five primes the charge vector cannot be either of

    (0, 2, 2, 4, 4)       (0, 2, 5, 2, 3).

These are groups 1 and 3 of the [low branch](../2026-12-28-mimosa53/Mimosa53Data.lean). Each has five possible exclusion sets. Of the 22 groups from the [classification](../2026-12-28-monarda53/README.md), nine low groups and all eleven high groups still need exclusions. The uniform lower bound remains 12.

## Why the search proves this

The [prefix search](Nigella53Run.lean) considers primes below 22,000 in increasing order. At each row it first tries the [certified price comparisons](../2026-12-28-nemesia53/Nemesia53Complete.lean). Otherwise it must account for the possibility of skipping the prime and the possibility of taking it. A take must fit the budget, have every required child available and leave at least one compatible exclusion set. The [list lemmas](Nigella53Lists.lean) show that taking a prime preserves the actual exclusion set and consumes exactly the listed children.

The theorem `ngl_groups` allows any continuation test. If a candidate exists and the search succeeds for its group, a feasible terminal state must pass that test with the eleven reserved slots restored. Here the test always returns false. Lean verifies success for both vectors using `decide +kernel`, so neither can arise. The proof requires no enumeration of primes above the cutoff for these two groups.

## Independent arithmetic and next cases

The [exact-fraction check](check.py) visits 137 states for group 1 and 219 for group 3. It also tries the five exclusion sets of each group separately and finds zero terminal selections in every run. See the [counts](independent.log).

For planning, the script checks the terminal fractions from the remaining groups using the denominator estimate and a price inequality that splits the remaining slots at a second cutoff. In the log, `den` and `two` refer to these two tests. The additional `empty` test checks whether the interval for the least unselected prime is empty. The `open` count is the number of selections surviving these initial tests. Cancelling common factors before the tests brings the total for `open` from 15,364 to 9,297.

Twelve further groups appear to need only the first two tests after cancellation. Their 238 terminal selections split into 157 denominator rejections and 81 price rejections. In the order of the eleven low groups followed by the eleven high groups, they are 2, 4, 6, 7, 10, 11, 14, 15, 16, 18, 20 and 22. **These twelve exclusions are numerical forecasts.** No theorem depends on the Python results.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 10 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 32 declarations including 20 theorem declarations. It excluded only the compiler’s partial implementation of `nglRun`. All theorem declarations and the logical definition were checked.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Nemesia53Complete` and its dependencies on `LEAN_PATH`. Keep the sibling directories `2026-12-28-mimosa53`, `2026-12-28-myrtle53` and `2026-12-28-narcissus53` available in both modes. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
