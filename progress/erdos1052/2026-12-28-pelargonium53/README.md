# Two prefix proofs and a reusable continuation for group 8

The [low branch](../2026-12-28-papaver53/README.md) has vector (1,3,2,2,4) on {11,17,19,53,79}. These proofs use the [optimized visitor](../2026-12-28-paulownia53/README.md) and have the same conclusions as the original search. They cover 32 more tasks in the group 8 plan, bringing the total including [the pilot](../2026-12-28-passiflora53/README.md) to 36 of 194. Tasks vary widely in cost. Groups 8 and 13 remain open and the cost bound remains 12.

## Coverage

The [first module](Pelargonium53Keys.lean) checks the full key numbered 31 and uses it in the proof for key 32. The [independent check](check.py) reproduces the exact ordered match once in the 20 states reached from key 32. The subtree at key 31 accounts for 4,741 of the 44,177 generated products in the original search.

The [second module](Pelargonium53Complete.lean) proves 16 paths, then uses 14 joins to establish two disjoint prefix results. Path lists in the Lean statements put the newest choice first. Each join uses the two immediate extensions of its own path. The independent check reconstructs each prefix from the original rows, compares the multiset of selections at every fork and runs the original continuation without caching.

| Theorem | Choices | Prefix leaves | Continuation states | Original products |
| --- | ---: | ---: | ---: | ---: |
| `psf08_t00008` | 23 | 39 | 569 | 42,335 |
| `psf08_t00029` | 26 | 69 | 958 | 74,204 |

The other 158 tasks include the final joins to the empty path. Only that root theorem will settle group 8.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 34 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 43 declarations including 41 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Paulownia53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-passiflora53`, `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
