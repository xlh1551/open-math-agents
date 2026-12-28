# Pruning the cost-12 search without losing a feasible selection

For Erdős 1052, assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost K = 12. The low branch has ν₁₁(n) = 2. [Mallow53](../2026-12-28-mallow53/README.md) supplies a selection P satisfying two product bounds. The search must exhibit a recorded subset of P for the candidate’s branch and vector.

[The state invariant](Marigold53Bounds.lean) keeps the keys J already taken and a witness A of keys still to take inside P. The remaining list L contains A. Its five charge budgets suffice for A, with exact payment at 11 on the low branch. Let u and v be the current outside and binary prices, w the outside weight and c the binary credit. Every such state satisfies

    u ≤ 1
    v ∏_{q∈L} min(1,c(q)) ≤ 1
    u v ∏_{q∈L} min(1,c(q)/w(q)) ≤ 1.

The last inequality uses the same witness in both tests. Allowing different choices in the two minima could give a weaker bound.

[`mrg_split`](Marigold53Complete.lean) proves that at least one successor preserves feasibility. If the head is in A, move it to J, pay its five costs and update both prices. Otherwise skip it. At an empty list the witness is empty, both prices are at most one and the low residual at 11 is zero. A recorded subset of J is then a subset of P.

[`mrg_complete`](Marigold53Complete.lean) transfers coverage of every feasible starting state to a recorded set disjoint from the entire outside forest. Coverage for the concrete lists and rejection of the possible outside forests remain open. The uniform lower bound stays at 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. An exact fraction check traced 10,278 states along all 309 supplied paths, checking both prices, all three pruning bounds and every charge update. The [standalone check](check.py) reads pinned inputs from the adjacent [numerical archive](../2026-12-28-cost12/README.md). No Lean proof depends on Python results.

The [audit](audit.py) checked 10 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 14 declarations including 11 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Keep the numerical directory alongside this one. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Mallow53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
