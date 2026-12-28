# Groups 5 and 12 excluded beyond the finite catalogue

For Erdős 1052 assume `FiveNoFive.Data n S`, S = {11,17,19,53,79}, ν₂(n) ≥ 17 and binary odd cost 12. Theorem [`pae_complete`](Paeonia53Complete.lean) excludes low (0,5,1,3,3) and high (0,4,2,3,3). Of the 22 original groups, low 8 and 9 and high 13, 17 and 19 remain. The low branch has ν₁₁(n) = 2. The uniform cost bound is still 12.

For each [generated shift](../2026-12-28-oxalis53/README.md) x = p+1, the [filter](Paeonia53Filter.lean) checks x ≡ 2 modulo 6 and gcd(p,100!) = 1. In the low branch, 11 cannot divide this shift because the two possible primes with that property lie below the cutoff. The tests are necessary conditions. A composite that passes the tests requires the same follow-up as a prime.

The [recursion](Paeonia53Run.lean) extends the selection by p and uses the next available interval. At zero remaining depth the search must still justify rejection using a direct inequality or an empty interval. Both [group decisions](Paeonia53Complete.lean) use the Lean kernel and the basic filter alone.

| Group | Prefix selections | Product scans | Candidates after filtering | Maximum depth | Largest bound on p+1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 | 64 | 7 | 25 | 1 | 1,547,676 |
| 12 | 925 | 47 | 139 | 2 | 439,338 |

The [independent arithmetic replay](check.py) uses exact rational bounds and builds products from subsets and prime powers. For each candidate that passes the congruence tests it compares divisibility by integers from 2 through 100 with the factorial test.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 8 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 32 declarations including 21 theorem declarations and omitted only the compiler-generated partial recursion helper for `paeRun`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Oxalis53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
