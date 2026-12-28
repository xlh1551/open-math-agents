# Three exact sets of small outside primes in group 13

Suppose `FiveNoFive.Data n S` holds with S = {11, 17, 19, 53, 79}, ν₂(n) ≥ 17 and binary odd cost 12. By [the previous classification](../2026-12-28-penstemon53/README.md), the only remaining row has charge vector (0, 4, 3, 3, 2) and 4 ∣ ν₁₁(n).

[Phlox53Complete](Phlox53Complete.lean) proves that the outside set `kdnOutside n S false` below 1,214 consists of **37, 43, 73, 241, 373, 577, 967 and 1153** together with exactly one of these three additions. Each alternative forces the corresponding Boolean test to fail.

| Task | Choices in chronological order | Extra primes | Compatible masks | Starting states |
|---|---|---|---:|---:|
| 2750 | 111111101011 | 607, 1213 | 2 | 29,793 |
| 3021 | 111111011110 | 631, 1087 | 6 | 10,372 |
| 4004 | 111111011010 | 631 | 19 | 22,668 |

The [independent calculation](independent.log) supplies the counts. In Lean, path lists put the newest choice first. A one selects a row. The [17 short exclusions](Phlox53Paths.lean) cover all other paths. [Prefix](Phlox53Prefix.lean) keeps a single witness and mask through the splits. [Exact](Phlox53Exact.lean) recovers the selected primes from the free entries and their children. Any further factor would strictly decrease the positive product of p/(p+1), contradicting the stored ratio. See `phx_complete` for the paired alternatives, `phx_forced` for the common eight and `phx_pending` for the three remaining decisions.

[Power](Phlox53Power.lean) processes six exponent bits at once and tries three common bounds and one interval before falling back to the full search. [Scan](Phlox53Scan.lean) uses a flat scan when no two remaining factors fit. [Search](Phlox53Search.lean) proves equivalence with the original Boolean search, including the fallback. [Pilot](Phlox53Pilot.lean) verifies the 20 path decisions and 19 joins up to task 38.

These 56 new tasks bring the fixed plan to 108 of 4,027. The three tests in the table remain unresolved. The common lower bound is still 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 85 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 195 declarations including 145 theorem declarations with five compiler-generated partial recursion helpers excluded and no theorem omitted.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Petunia53Complete` and its dependencies on `LEAN_PATH`. In both modes the independent check reads the sibling directories `2026-12-28-perilla53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
