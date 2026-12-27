# Binary prices on support 41

[The theorem hlp_complete](Hellebore41Complete.lean) applies to a closed set $W$ of ordinary primes in a larger set $T$ under `FiveNoFive.Data n S` with $S=\{11,17,19,41,79\}$. Let $L$ be the terminals of $W$. Choose any $E\subseteq L$.

Assign the five labels respective rates $a_s=1+t_s/10^6$ with $t=(28,25,25,3,3)$. Write $D(q)=\prod_s a_s^{\nu_s(q+1)}$ and $Y(q)=(q-c(q))/(q+1)$, with $c(q)$ from the [165 coefficients](Hellebore41Data.lean), or one outside the list. Then

$$\prod_{q\in E}Y(q)\prod_{q\in L\setminus E}Y(q)D(q)\le
\prod_{s\in S}a_s^{\mathrm{charge}(T,s)-\mathrm{charge}(E,s)}
\prod_{q\in W}\frac q{q+1}.$$

This allows the same terminals to enter both the binary and outside comparisons. [Pair](Hellebore41Pair.lean) handles two ordinary children, with a special bound at 43 and 73. [Smooth](Hellebore41Smooth.lean) and [Rows](Hellebore41Rows.lean) reduce the single-child cases to 28 multipliers and 4,620 comparisons. The [arithmetic check](independent.log) accounts for these as 4,006 default bounds, 528 composite exclusions and 86 bounds using listed coefficients. It also verifies all 276 pairs below 1,000.

## Verification

The [axiom audit](audit.py) covers 29 named statements. The [separate kernel replay](kernel.log) checks 85 declarations, including 63 theorem declarations. No declarations were omitted. The [final reports](Hellebore41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Hibiscus41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
