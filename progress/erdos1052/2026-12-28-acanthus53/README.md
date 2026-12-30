# Counting divisors of the five exponents

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. Write aₛ = νₛ(n) for s in S = {11,17,19,53,79}, and let uₛ be the odd part of aₛ. Write τ for the number of positive divisors.

The [main theorem](Acanthus53Complete.lean) gives **τ(u₁₁) + τ(u₁₇) + τ(u₁₉) + τ(u₅₃) + τ(u₇₉) ≤ 22**. Under the first three assumptions, acn_raise gives index at least 61 if the sum exceeds 22. The case of index sixty remains open.

## Why each divisor uses a different root

For a positive even exponent a, [factor](Acanthus53Factor.lean) sᵃ + 1 into the absolute values of Φ_d(s) over divisors d of 2a that do not divide a. If a = 2ᵏu with u odd, those indices are exactly 2ᵏ⁺¹ times the divisors of u. For example, a = 12 gives indices 8 and 24. At base 11 the two factors are 14,642 and 214,344,241.

Each factor is greater than two. The product is indivisible by four, so each factor has an odd prime divisor. The [supply argument](Acanthus53Supply.lean) shows that such a prime is an ordinary outside root. If two different factors shared it, its square would divide their product and hence 2n. That would put the prime among the repeated bases, a contradiction. This works across different bases as well as within one base. The [injection](Acanthus53Count.lean) therefore bounds the sum by the number of roots, even before specifying the cost and index on this five-base branch. [Abelia53](../2026-12-28-abelia53/README.md) bounds that number by 22 under the stated hypotheses.

## A weighted bound

In the same order of bases, acn_height gives

    3542 a₁₁ + 4185 a₁₇ + 4349 a₁₉ + 5865 a₅₃ + 6455 a₇₉ ≤ 523986010112.

The five coefficients cₛ satisfy 2^cₛ ≤ s^1024 by exact integer comparison. Multiply these inequalities after raising each to the corresponding exponent and use [Ziziphus53](../2026-12-28-ziziphus53/README.md) on the product of shifted powers.

## Verification

The ordinary forest uses @tctx’s reachability construction from Left to Solve PR #72340. The [independent script](check.py) checks the five weights and 320 finite factorization examples by exact division, covering each base and every even exponent from 2 to 128. The general proof is in Lean. See the [example output](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Abelia53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 42 declarations including 37 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

