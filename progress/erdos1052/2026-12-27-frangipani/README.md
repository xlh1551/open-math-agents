# One set of 46 candidates for the four product inequalities

[FrangipaniComplete](FrangipaniComplete.lean) proves that a single subset $X$ of 46 candidate primes must satisfy the outside bound and all three binary bounds simultaneously. The theorem concerns the middle case of Erdős 1052 under FiveNoFive.Data, $S=\{11,17,19,53,79\}$, $\nu_2(n)\ge17$, $\nu_{11}(n)\ne2$, $4\nmid\nu_{11}(n)$ and odd cost $K\le22$. Excluding every such subset and charge vector is a separate problem.

## The common subset

Take the actual terminals of the anchor forest lying in the [candidate set](FrangipaniSmooth.lean). Write $h_s$ for the charge of the binary forest at $s$ and $x_s$ for the charge of $X$. Each $x_s\le h_s$. For each of the three tables of [Feverfew](../2026-12-27-feverfew/README.md), the same $X$ satisfies

$$Y(131071)Y(524287)\left(1-\frac1{805306368}\right)
\prod_{q\in X}Y(q)
\le r(1+2^{-30})\prod_{s\in S}\mu_s^{h_s-x_s}.$$

Here $m=\nu_2(n)+1$ minus the charge at 2, $M=\prod_{s\in S}s^{h_s}$ and $r=2^{m+1}/(3M)$. The anchor forest is disjoint from the remaining outside forest, so [Fleabane](../2026-12-27-fleabane/README.md) also applies with $X$ deleted from the 44 outside discounts.

## Which factors can be omitted?

A terminal $q$ is paid if some $s\in S$ divides its shift $q+1$. Otherwise it is free.

* For paid terminals with $q+1\le10^6$, the smooth shift enumeration has 631 entries. The residue and label conditions leave 248 candidates. Proper divisors exclude 177. Of the remaining 71 primes, exactly 43 have credit below one in at least one table. The [paid comparison](FrangipaniPaid.lean) certifies all 28 other primes, using $11^2\mid76472$ and $17^3\mid78608$ for two exceptional rows. For larger shifts, one rate of at least $1+2/10^6$ suffices.
* The three free candidates are 7, 127 and 8191. The forced chain through 61 puts 31 outside the binary forest. [The free comparison](FrangipaniFree.lean) retains the factors for 131071 and 524287. All remaining free shifts have the form $2^v$ for odd $v\ge31$. Summing the deficits $2/2^v$ gives at most $1/805306368$. [The tail bound](FrangipaniTail.lean) combines these estimates, allowing either retained prime to be absent.

## Verification

The [arithmetic check](check.py) reconstructs the smooth products and the union of the three discount sets. The [audit](audit.py) covers 23 named proofs in five modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 50 declarations including 41 theorem declarations with no omissions. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With FeverfewComplete, FleabaneComplete and their dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
