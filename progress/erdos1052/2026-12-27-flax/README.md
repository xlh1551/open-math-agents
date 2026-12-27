# A list covering all small primes in the outside forest

[FlaxComplete](FlaxComplete.lean) proves that every vertex below 160000 in a closed set of ordinary primes omitting 31 lies in a [list of length 683](FlaxData.lean). The hypotheses are FiveNoFive.Data on the support $S=\{11,17,19,53,79\}$. The last theorem, flx_complete, applies this to the outside set from [Eutrema](../2026-12-27-eutrema/README.md) when $4\nmid\nu_{11}(n)$ and the ten removed primes satisfy eutChosen.

## How to check coverage

Let $P$ be the product of the entries and set $B=P(2\cdot11\cdot17\cdot19\cdot53\cdot79)^{17}$. For every such vertex $r$, strong induction gives $r+1\mid B$. Indeed, every ordinary prime factor of $r+1$ is a smaller vertex and so belongs to the list by induction. Each occurs only once by [Evergreen](../2026-12-27-evergreen/README.md). Every remaining prime factor can occur at most 17 times because $r+1\le160000<2^{18}$.

The [finite check](FlaxRows.lean) divides the progression $r\equiv1\pmod 6$ into 64 intervals. Whenever $r+1\mid B$, the number $r$ is either 1, 31, a listed entry, or has a proper divisor from a table of 68 witnesses. Primality and the exclusion of 31 leave only listed entries. The proof allows many entries to be absent from a given forest.

[Independent arithmetic](check.py) finds 26,667 positions below the cutoff. Exactly 2,513 pass the divisibility test, comprising 683 entries, two exceptions and 1,828 composites. A second construction uses only smaller prime children and recovers the same list. It counts 53, 342, 265 and 23 entries with zero, one, two and three ordinary children respectively. Pricing these vertices and controlling the tail above the cutoff are separate steps.

## Verification

The [audit](audit.py) covers 18 named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds give matching reports. [Kernel replay](kernel.log) checked 49 declarations including 39 theorem declarations with no omissions. Local builds reused intermediate modules from selected signed proof sources while changing the base import path.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the earlier packages through Evergreen. With EvergreenComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
