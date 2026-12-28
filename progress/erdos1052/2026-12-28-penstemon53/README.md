# Only high group 13 remains at binary cost twelve

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 12` in the Erdős 1052 reduction. The [final module](Penstemon53Complete.lean) proves three consequences.

* `pst_low` rules out ν₁₁(n) = 2. This closes group 8, the last low row in [Papaver53](../2026-12-28-papaver53/README.md).
* `pst_complete` shows that 4 divides ν₁₁(n) and the charge vector in support order is (0,4,3,3,2). It retains the transfer to an arbitrary continuation for this row with its 21 masks.
* `pst_pending` gives the exact remaining obstruction. Proving `pnxPiece false (ppvVector false) (ppvMasks false) [] = true` would contradict the hypotheses.

The high decision remains open in Lean. The common cost bound remains 12. An upper bound for ν₂(n) and the original problem also remain open.

## How the low proof is assembled

The last low vector is (1,3,2,2,4). The [root proof](Penstemon53Root.lean) ends with `psf08_t00193`, a proof of `pnxPiece true (ppvVector true) (ppvMasks true) [] = true`. It combines results from the [pilot](../2026-12-28-passiflora53/README.md), [the first two prefix proofs](../2026-12-28-pelargonium53/README.md) and the nine decision modules in this package. The [shortcut for multiples of 11](../2026-12-28-paulownia53/README.md) preserves the original search statements.

| Modules | Full continuation keys | Prefix paths | Joins |
| --- | ---: | ---: | ---: |
| Passiflora53 and Pelargonium53 | 5 | 17 | 14 |
| [A](Penstemon53A.lean), [B](Penstemon53B.lean), [C](Penstemon53C.lean), [D](Penstemon53D.lean) | 36 | 0 | 0 |
| [E](Penstemon53E.lean), [F](Penstemon53F.lean), [G](Penstemon53G.lean), [H](Penstemon53H.lean) | 4 | 27 | 27 |
| [Root](Penstemon53Root.lean) | 0 | 31 | 33 |
| Total | 45 | 75 | 74 |

Each join uses both immediate extensions of the same prefix. Each key includes the depth, lower bound, remaining cost, both terms of the reduced ratio and the ordered list of available children. The previous proofs supply 36 tasks and the present package supplies 158. Additional theorems batch decisions or transfer the result.

The [independent check](check.py) reads the Lean statements, reconstructs the tree and compares the multiset of all 1,444 prefix leaves with a fresh traversal from the empty path. It checks that each of the 45 cached keys matches exactly once with all the cuts at its use site active. Running each task separately and expanding every reused key once reproduces the original 10,069 continuation states and 1,275,350 product visits. The Lean proof uses kernel decisions and theorems for the joins and cached states. It requires no assumptions about this numerical check.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 169 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 263 declarations including 223 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Pelargonium53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-pelargonium53`, `2026-12-28-passiflora53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
