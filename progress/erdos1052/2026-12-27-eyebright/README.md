# Three binary weight tables and 28 remaining multipliers

[EyebrightComplete](EyebrightComplete.lean) reduces the local comparisons of [Evergreen](../2026-12-27-evergreen/README.md) to one finite family under the five-base hypotheses on support 53. For a closed set $W$ of ordinary primes write $Z$ for its terminals. For each of the three [coefficient tables](EyebrightData.lean) define

$$Y(q)=\frac{q-c(q)}{q+1},\qquad D(q)=1-\frac{c(q)}q.$$

Coefficients are in $[1/1000,1]$ with default value one. Suppose $a(r)\ge1$ on $W$. For each listed $q$ and each of the 28 listed multipliers $k$, assume $D(q)\le a(r)Y(r)$ whenever $r=qk-1\in W$. The conclusion is

$$\prod_{q\in Z}Y(q)\le\left(\prod_{r\in W\setminus Z}a(r)\right)\prod_{q\in W}\frac{q}{q+1}.$$

The comparisons in this hypothesis still have to be supplied for the intended rates. The result does not eliminate an odd cost by itself.

## Why the remaining list suffices

With one ordinary child $q$, the shift $r+1=qk$ has $k\equiv2\pmod 6$ and no prime factors outside $\{2,11,17,19,53,79\}$. If $q$ is unlisted or $k\ge2000$, then $k c(q)\ge2$. This gives $D(q)\le1-2/(r+1)\le Y(r)$. The [sieve](EyebrightComplete.lean) proves that every remaining $k$ occurs in the list.

With at least two children, choose $q<p$. [The pair argument](EyebrightPair.lean) gives $D(q)D(p)\le Y(r)$. For $p\ge1000$, the lower bound on $c(q)$ suffices. A default coefficient also gives the comparison. Each table has 22 explicit entries below 1000, leaving 231 unordered pairs. The pair 43 and 73 requires the exact value $Y(6277)$ when $r+1=2qp$. In every other occurrence of this pair, $r+1\ge4qp$.

## Verification

[The independent arithmetic check](check.py) tests the tables and the multiplier list. The [audit](audit.py) covers 15 named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds match. [Kernel replay](kernel.log) checked 76 declarations including 44 theorem declarations with no omissions. The local builds kept intermediate modules from selected signed proof sources while changing the base import path.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the earlier packages through Evergreen. With EvergreenComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
