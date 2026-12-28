# Only branch H remains, with 37 to 43 outside primes

[Theorem svx_complete](Salvia53Complete.lean) assumes `FiveNoFive.Data n S`, S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12`. Let O = `kdnOutside n S false`. Its members below 4,663 are exactly

    V = {37, 43, 73, 241, 373, 577, 607, 967, 1153, 1213, 1291,
         1933, 2311, 3001, 4027, 4597, 4621}.

The remaining set P = O ∖ V has 20 to 26 members. At least four are below 50,000 and at least seven are below 2⁷³. At least twelve are at least 2⁴⁹, and one is at least 2⁸²³⁰⁴.

## Why G is excluded

[Task 976](Salvia53Root.lean) covers 7,753 starting states. Earlier results excluded 6,653 of them. The 425 decisions for task 852 handle all 1,100 states in G. Nine additional joins finish task 976. The [independent check](check.py) reconstructs the tree and compares the states with their multiplicities against a direct traversal. See the [arithmetic log](independent.log). Of the 4,027 tasks in group 13, 2,407 are now checked. Branch H at task 2565 still has 8,811 starting states.

## How the bounds follow

The 17 primes in V use 28 of the 54 available powers of two. For every subset T of P, `svx_budget` gives

    |O| + ∑ q ∈ T, ν₂(q+1) ≤ 43 + |T|.

Together with the [lower bound of 37](../2026-12-28-rue53/README.md), this leaves at most six powers of two beyond one per prime in P. The proof of `svx_seven` uses the same six-factor interval as that lower bound. If the seventh prime in P were at least 2⁷³, the first six would have to lie in the excluded product interval. Absorbing seven small primes bounds the resulting denominator by 2³⁷⁷. Using four instead gives a bound of 2²¹². The theorem `svx_ranks` derives thirteen size constraints from these bounds.

The cost-12 case remains open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 469 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 702 declarations including 613 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Rue53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-petunia53`, `2026-12-28-poppy53`, `2026-12-28-rosemary53`, `2026-12-28-phlox53`, `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
