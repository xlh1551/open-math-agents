# At most seventeen large ordinary outside primes at index 60

Suppose `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. The five repeated bases are 11, 17, 19, 53 and 79. Write B for the sum over S of the divisor counts of the odd parts of the exponents νₛ(n).

[The final theorems](Anemone53Complete.lean) give the following conclusions.

* **aem_large** proves that when `kdnM n S = 60`, at most 17 ordinary outside primes are at least 2^107.
* **aem_complete** proves B ≤ 17 in this case. This improves the bound of 18 from [Amaranth53](../2026-12-28-amaranth53/README.md).
* **aem_raise** proves that B > 17 forces `kdnM n S ≥ 61`.

The result permits 18 ordinary outside roots in total. It leaves the index-60 case open.

## Covering every path

[Anagallis53](../2026-12-28-anagallis53/README.md) reduces the bound to a cover of a search with two selection points. A single early numerator, terminal state and ordered path are fixed before choosing the search piece. The [routing theorem](Anemone53Route.lean) fills the coverage requirement from four families of decisions.

1. Outside three selected depth-13 numerators, seven [intervals](Anemone53Buckets.lean) cover all numerators and permit every later state and path. Each threshold belongs to the interval on its right.
2. At a selected numerator, if the terminal state fails the `alyBusy` test, both values of the Boolean test on its numerator are covered. Both pieces permit every path.
3. If the state passes `alyBusy` and the first minimum differs from 2,166,721, six cases cover the residue of the quotient of that minimum by 1,214 modulo 6.
4. If the first minimum equals 2,166,721, three cases cover the residue of the quotient of the second minimum by 2,898 modulo 3.

The gates impose no assumption about the relation between the early numerator and the terminal state. Each of the 18 decisions uses `decide +kernel`. The [assembly](Anemone53Checks.lean) proves `anxCover 18 (2^107) 5 13`. The [Ambrosia53 injection](../2026-12-28-ambrosia53/README.md) associates different divisor indices with distinct ordinary outside roots strictly above 2^107. This gives the bound on B.

## Verification

The [arithmetic checker](check.py) checks the emitted selectors and decision statements and replays the 18 pieces. It compares the union against the full traversal. All 150,804 events agree. Exactly three starting states occur in nine pieces each, and two events on the exceptional first step occur in three pieces each. See the [recorded output](independent.log). Lean proves coverage separately from these counts.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Anagallis53Complete and its dependencies already built. Keep the sibling sources available for the arithmetic check.

The [audit](audit.py) checks 25 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 49 declarations including 43 theorem declarations, with zero omissions. A clean archive build reproduced all reports and the kernel replay.
