# At most fourteen divisor indices at index 60

Let `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. The support is {11, 17, 19, 53, 79}. Write B for the sum of the divisor counts of the odd parts of the five exponents νₛ(n).

[The final theorems](Aster53Complete.lean) give **B ≤ 14 if the index is 60**. Consequently B ≥ 15 forces the index to be at least 61. These implications leave the case of index 60 open for smaller values of B.

## One index beyond the five dyadic indices

[Anthemis53](../2026-12-28-anthemis53/README.md) reduces the new bound to finding one additional qualifying index. If every exponent has odd part 1, then B = 5. Otherwise some odd part has a prime divisor k. Write the exponent as 2^t u with u odd and put x = s^(2^t). The [factor identity](Aster53Index.lean) for the index 2^(t+1)k reads

    F · (x + 1) = x^k + 1.

The factor F is odd. If it is a single odd prime q, then (q+1)(x+1) = x^k + x + 2. Hence a seventh power of a support prime dividing q+1 would also divide x^k + x + 2. The [prime-power argument](Aster53Prime.lean) and the [bound](Aster53Bound.lean) use the exclusion of these divisibilities. The earlier height estimate gives k < 2^18.

## The finite calculation

The [residue rows](Aster53Rows.lean) track representatives below the height cutoff. For each support prime p distinct from s, start with the odd part of p−1 as period and multiply the period by p at each increase in the modulus. The [table](Aster53Table.lean) checks these periods and the absence of a surviving row modulo p^7. If p equals s the expression is 2 modulo p for positive k.

The [coverage proof](Aster53Exclude.lean) shows that any actual counterexample within the cutoff would have a surviving representative at every stage. This justifies the finite test even for exponents much larger than the first period.

The [independent calculation](check.py) uses Python modular powers. It checked all 76 same-base cases, 2,128 positive-level periods and 12,268 candidate representatives. The [log](independent.log) records ten survivors at the sixth level and none at the seventh.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Anthemis53Complete and its dependencies already built.

The [audit](audit.py) checks 17 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 42 declarations including 36 theorem declarations with zero omissions. A clean archive build reproduced the reports and kernel replay.
