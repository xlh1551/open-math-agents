# Skipping multiples of eleven in the low branch

The low case in [Papaver53](../2026-12-28-papaver53/README.md) has charge vector (1,3,2,2,4) on {11,17,19,53,79}. The two possible exceptions with parent 43 or 373 belong to the prefix. In the continuation the least missing prime p is at least 22,000. The existing low filter rejects every shift x = p + 1 divisible by 11. Further multiplication preserves divisibility, so we can skip an entire branch of the product search.

## Proof

* [Paulownia53Scan](Paulownia53Scan.lean) proves `pwl_clear`. If every product in a class passes the callback and the remaining factors preserve the class, the whole search succeeds there. The strict inequality top < x · 2^f ensures the recursion has enough fuel f, since each multiplication increases the product by a factor of at least two. If the first factor already exceeds the available range, sortedness excludes the rest.
* [Paulownia53Visit](Paulownia53Visit.lean) drops 11 when it heads the sorted list and otherwise keeps the original list. Theorem `pwl_visit` proves equality with the original low visitor for every callback, interval and list of available children.
* [Paulownia53Complete](Paulownia53Complete.lean) proves `pwl_run` for every depth and cache. With the same cache proofs as in [Passiflora53](../2026-12-28-passiflora53/README.md), `pwl_done` and `pwl_block` give the original `pnxDone` and `pnxPiece` conclusions.

## Numerical check

The [independent checker](check.py) compares the ordered outputs of the two scans on 25 small configurations and on all 2,468 scans encountered in an arithmetic traversal of group 8. The traversal starts with 1,444 prefix leaves and makes 8,625 child calls. It still visits the same 10,069 states.

| Products visited | Original | With the shortcut |
| --- | ---: | ---: |
| Entire traversal | 1,275,350 | 660,401 |
| Largest prefix leaf | 785,365 | 374,950 |
| Largest single scan | 6,835 | 2,853 |

The 48.2% saving measures generated products in this numerical traversal. Both group 8 and group 13 remain open in Lean. The high branch lacks this filter, so it still uses the full list. The common cost bound remains 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 10 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 37 declarations including 23 theorem declarations and omitted only the compiler-generated partial recursion helper for `pwlRun`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Passiflora53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
