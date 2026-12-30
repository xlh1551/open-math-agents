# A divisor-count bound of fifteen at index 60

Suppose `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. The five repeated bases are 11, 17, 19, 53 and 79. Let B be the sum, over those bases, of the divisor counts of the odd parts of the exponents νₛ(n).

[The final theorems](Angelica53Complete.lean) prove that **B ≤ 15 when the index is 60**, and that B ≥ 16 implies an index of at least 61. These implications leave index 60 open for smaller values of B.

## Using both prime counts

Let R be the ordinary outside roots and H the ordinary outside primes at least 2^107. [Amaranth53](../2026-12-28-amaranth53/README.md) gives |R| ≤ 18. [Anemone53](../2026-12-28-anemone53/README.md) gives |H| ≤ 17. For each of the B cyclotomic indices, choose one large root using [Ambrosia53](../2026-12-28-ambrosia53/README.md). These choices are distinct and belong to both R and H. Denote their image by I.

The bases 11, 19, 53 and 79 each force one more entry in the two counts. For each of them, let t be the exponent of 2 in νₛ(n). The [dyadic index](Angelica53Dyadic.lean) has factor F = s^(2^t) + 1, with 12 ≤ t < 28.

* If F has an odd prime divisor distinct from its selected root q, this gives an additional root in R outside I.
* Otherwise squarefreeness forces F = 2q. Since 2(q+1) = s^(2^t) + 3, the [modular checks](Angelica53Residues.lean) exclude the square of every fixed prime label from q+1. Its other prime factors are ordinary children of q and also have multiplicity one. Thus q+1 is squarefree and has at most 61 prime factors. Its size exceeds (2^107)^61. A [large child](Angelica53Child.lean) must occur, giving an element of H outside I.

An additional root determines its own cyclotomic index. An ordinary child determines its parent and therefore the parent's index. The four bases thus [inject into the disjoint sum](Angelica53Spare.lean) of the two remainders. Consequently

    2B + 4 ≤ |R| + |H| ≤ 18 + 17 = 35.

This forces B ≤ 15. The intermediate inequality counts the two sets separately even when they overlap.

## Verification

The [independent calculation](check.py) checks the modular table using multiplicative periods and direct modular powers. It also checks the height weights and the size comparison. The [log](independent.log) records all 384 modular cases. Lean verifies the table by repeated squaring and proves the implications and injection separately.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Anemone53Complete and its dependencies already built.

The [audit](audit.py) checks 22 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 49 declarations including 41 theorem declarations, with zero omissions. A clean archive build reproduced all reports and the kernel replay.
