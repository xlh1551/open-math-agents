# At most eighteen ordinary outside roots at index 60

Under FiveNoFive.Data n S, assume ν₂(n) ≥ 17 and oddCost S (sourceForest n S 2) = 13. The fixed set S has prime bases 11, 17, 19, 53 and 79. An ordinary outside prime is a root if it divides s^νₛ(n) + 1 for some s in S.

The [three theorems](Amaranth53Complete.lean) improve the bound of [Ajuga53](../2026-12-28-ajuga53/README.md) by one.

* If kdnM n S = 60, **amr_roots** proves at most 18 ordinary outside roots.
* In the same case, **amr_complete** bounds the sum over S of the divisor counts of the odd parts of the exponents νₛ(n) by 18.
* If the sum exceeds 18, **amr_raise** proves that kdnM n S ≥ 61.

The case of index 60 with a smaller sum remains open. This is a partial result toward Erdős 1052.

## Proof

Suppose at least 19 roots exist. The [ordered search theorem](../2026-12-28-alisma53/Alisma53Complete.lean) would then supply a genuine path through six successive least primes. [Alyssum53](../2026-12-28-alyssum53/README.md) assigns every such path to one of fifteen searches. Its partition uses four pieces indexed by the prefix numerator for ordinary starting states. At three selected states, eight pieces use the first minimum unless it equals 2,166,721. Three pieces use the second minimum in that exceptional case.

[Alnus53](../2026-12-28-alnus53/Alnus53Complete.lean) certifies both packed lookup tables. Each of the fifteen decisions uses `decide +kernel` to check rejection for the corresponding search. [amr_checks](Amaranth53Checks.lean) assembles the four, eight and three cases into the exact hypothesis of the partition theorem. The [final application](Amaranth53Complete.lean) supplies both certificates and all fifteen checks. It needs no further computational premise.

## Arithmetic cross-check

The [Python checker](check.py) compares the unrestricted search against all fifteen pieces. The [recorded calculation](independent.log) checks coverage of the 43,339 admitted paths. The three pieces for the exceptional first minimum share one first step. The checker also enumerates 5,707,070 odd products without table lookups and recovers the same 3,969 paths after the arithmetic tests. The Lean proof is independent of these Python results.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Alnus53Complete` and its dependencies on `LEAN_PATH`. Keep the sibling releases available for the arithmetic checker. Run one Lean process at a time.

The [kernel replay](kernel.log) checked 37 declarations including 37 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

