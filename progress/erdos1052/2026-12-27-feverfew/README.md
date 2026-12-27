# Single-child comparisons for the three binary weight tables

[Eyebright](../2026-12-27-eyebright/README.md) reduced the local binary bound to explicit children and 28 multipliers. [FeverfewRows](FeverfewRows.lean) checks every combination for each of the three tables. [FeverfewPrice](FeverfewPrice.lean) applies the inequalities to a closed set of ordinary primes. [FeverfewComplete](FeverfewComplete.lean) accounts for factors of the five repeated primes in the shifts of selected terminals.

## Each local comparison

For $s$ in $S=\{11,17,19,53,79\}$ set $\mu_s=1+P_s/10^6$. In that order, the three vectors $P$ are $(28,25,25,3,3)$, $(12,12,9,3,4)$ and $(10000,15,4,2,10)$. Write $a(q)=\prod_{s\in S}\mu_s^{\nu_s(q+1)}$. For a single child $q$ with parent $r=qk-1$, the product of $\mu_s$ over labels dividing $k$, taken once each, is at most $a(r)$. It suffices to verify

$$1-c(q)/q\le Y(r)\prod_{s\in S,\ s\mid k}\mu_s,\qquad Y(r)=\frac{r-c(r)}{r+1}.$$

The first check uses $c(r)=1$, the largest possible value. For the remaining rows either a proper divisor rules out $r$ as a prime, or the exact coefficient gives the comparison. The table gives counts in that order.

| Rates | Worst coefficient | Composite parent | Exact coefficient | Total |
| --- | ---: | ---: | ---: | ---: |
| Primary | 3,988 | 490 | 86 | 4,564 |
| Secondary | 3,984 | 494 | 86 | 4,564 |
| Tertiary | 3,958 | 467 | 83 | 4,508 |

## Charging the terminals

Assume *FiveNoFive.Data* on support 53. Let $W$ be a closed set of ordinary primes, $Z$ its terminals, $E\subseteq Z$ and $T\supseteq W$. Write $h_s(V)=\sum_{q\in V}\nu_s(q+1)$. For each table the conclusion is

$$\prod_{q\in E}Y(q)\prod_{q\in Z\setminus E}Y(q)a(q)
\le\left(\prod_{s\in S}\mu_s^{h_s(T)-h_s(E)}\right)\prod_{q\in W}\frac{q}{q+1}.$$

Only the multiplicities left after subtracting the selected shifts appear on the right. The outside weights and the finite cost search still require separate proofs.

## Verification

[The independent check](check.py) recomputes the 13,636 rows and tests the product accounting on 150 synthetic forests. [The audit](audit.py) covers 14 named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds match. [Kernel replay](kernel.log) checked 45 declarations including 33 theorem declarations with no omissions. The local builds retained intermediate modules from selected signed sources when changing the base import path.

Run `bash verify.sh` with the adjacent dated folders, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the earlier packages through Eyebright. With EyebrightComplete and its imports on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
