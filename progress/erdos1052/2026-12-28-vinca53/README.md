# Bounding the next vertex of an ordinary forest

The theorem [vnc_complete](Vinca53Complete.lean) gives two linear inequalities for the least vertex m of a remaining nonempty ordinary set W. Write R(W) for the product of q/(q+1) over W and P for the product already removed. Suppose P ≥ 0 and the target interval is l ≤ P R(W) ≤ u.

Suppose every odd prime in the shifted values q+1 over W occurs with multiplicity at most one in total, and every such prime belongs to W or an available set A. The conclusion is

    l (m+1) ≤ P m,
    (P−u) (m−1) ≤ 2 (|A|+2) P.

The first inequality uses R(W) ≤ m/(m+1). The second is a finite upper bound for the next candidate whenever P > u.

## Proof

Arnica is available through the preceding package. Its theorem arn_deficit_bound bounds 1 − R(W) by twice the sum of 1/(q−1) over terminals relative to W. It applies to a subset of the ordinary vertices even after removing children. No closure assumption on W is needed.

Each terminal having a shift with an odd prime factor consumes a distinct member of A by [vnc_count](Vinca53Leaves.lean). The contribution of these terminals is at most |A|/(m−1). The other terminal shifts are powers of two. In ascending order, their denominators q−1 at least double at each step. The [geometric estimate](Vinca53Series.lean) bounds their contribution by 2/(m−1). Combining gives the upper inequality.

For index sixty in Erdős 1052 this bound is intended for the prime square case after [Viola53](../2026-12-28-viola53/README.md). Applying it to that case still requires constructing A on each side of the split, maintaining its properties when the next vertex is removed, proving the tight ratio intervals and certifying a finite search. This package does not exclude prime squares.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Three modules report eight theorems. The independent [checker](check.py) tests 24,575 nonempty examples of shifted values with distinct odd prime factors, including 16,528 having both kinds of terminal and at least one internal vertex. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Viola53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 15 declarations including 12 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
