# Splitting the remaining cost-12 searches

For Erdős 1052, [Paeonia53](../2026-12-28-paeonia53/README.md) leaves five charge groups on S = {11,17,19,53,79}. Checking an entire group in one kernel decision can exceed memory. The following four modules allow these checks to be divided into smaller proofs. The number of open groups is unchanged here.

* [Fermat](Pandanus53Fermat.lean) proves that the base-2 test accepts each eligible prime. A surviving composite still needs a continuation. For example, 2047 = 23·89 passes the base-2 test.
* [Cache](Pandanus53Cache.lean) permits a previously checked subtree to be skipped. The key is the complete tuple of remaining depth, lower bound, unspent cost, denominator, numerator and ordered list of free children. For fixed branch and filter, `pnx_run` proves equality to the original search given a proof for every listed key.
* [Path](Pandanus53Path.lean) advances the initial state by a sequence of skip and take decisions. It stores the most recent choice first. The two child proofs imply success at their parent. Splitting an already reached leaf preserves its outstanding obligation.
* [Complete](Pandanus53Complete.lean) combines these methods for depth six. Theorem `pnx_complete` shows how a root proof contradicts the continuation transfer for an actual row under the same support, valuation and cost hypotheses. The kernel checks a two-part example on the previously excluded group 7.

The [independent arithmetic check](check.py) compares binary powering with modular exponentiation over all integers from 374 through 57,999. All 5,799 primes in this range pass, along with 57 composites. It also rechecks 96 distinct continuation keys on group 12 and compares the results for all 925 roots with and without those keys.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checked 15 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 79 declarations including 48 theorem declarations and omitted only the compiler-generated partial recursion helpers for `pnxPow`, `pnxRun` and `pnxAt`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Paeonia53Complete` and its dependencies on `LEAN_PATH`. The independent check in both modes reads files from the sibling directories `2026-12-28-paeonia53`, `2026-12-28-oxalis53`, `2026-12-28-orris53`, `2026-12-28-oleander53`, `2026-12-28-mimosa53`, `2026-12-28-myrtle53`. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
