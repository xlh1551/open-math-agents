# A congruence test for the last high row

The [last outstanding row](../2026-12-28-penstemon53/README.md) at binary cost 12 has vector (0,4,3,3,2) on {11,17,19,53,79}. The high search allows multiples of 11. A different shortcut follows from the requirement that a shift x = p + 1 must be 2 modulo 6, hence 2 modulo 3.

## Search equivalence

[Perilla53Scan](Perilla53Scan.lean) checks that every factor is at least two and every factor above 53 is 1 modulo 3. In a sorted list, once the head exceeds 53, the remaining factors all preserve the residue modulo 3. If x has the wrong residue, no descendant can pass the existing filter. The proof applies `pwl_clear` with a class stable under multiplication by the remaining factors. If the residue is correct, the original scan handles that suffix.

[Perilla53Visit](Perilla53Visit.lean) falls back to the original algorithm whenever the factor test fails. This gives equality on arbitrary input lists. [Perilla53Search](Perilla53Search.lean) lifts the equality to every depth and cache. The wrappers `prl_done` and `prl_block` retain the original `pnxDone` and `pnxPiece` statements.

## Pilot in group 13

The [pilot](Perilla53Complete.lean) checks one prefix with 37 choices, covering two prefix leaves. Key 40 uses key 39. The prefix proof 139 uses keys 40 and 41. The independent [numerical check](check.py) compares the resulting candidates against expansion by subsets and powers. It exercises 30 additional small cases including lists that fail the guard.

| Task | Continuation states | Scans | Original products | With residue test |
| --- | ---: | ---: | ---: | ---: |
| 39 | 107 | 12 | 8,349 | 5,299 |
| 40 | 326 | 46 | 23,894 | 15,873 |
| 41 | 325 | 40 | 11,910 | 8,300 |
| 139 | 406 | 71 | 19,085 | 13,393 |
| Total | 1,164 | 169 | 63,238 | 42,865 |

The rows count each reused subtree once. The numerical saving of 32.2% refers to generated products in this pilot. The proof covers four of 4,027 planned tasks. Group 13 remains open, as does the step from the common cost bound of 12 to 13.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 13 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 61 declarations including 35 theorem declarations and omitted only the compiler-generated partial recursion helpers for `prlScan`, `prlGen` and `prlRun`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Penstemon53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
