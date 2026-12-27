# A finite feasibility condition for odd cost at most 22

[FumitoryComplete](FumitoryComplete.lean) turns the common terminal bound of [Frangipani](../2026-12-27-frangipani/README.md) into a search over a vector and two subsets. The theorem fmt_complete proves that every candidate in the middle case of odd cost at most 22 must supply a feasible triple. The conditional corollary fmt_exclude would give $K\ge23$ if the search space were proved empty. **That finite exclusion remains open here.**

Assume FiveNoFive.Data with $S=\{11,17,19,53,79\}$, $\nu_2(n)\ge17$, $\nu_{11}(n)\ne2$ and $4\nmid\nu_{11}(n)$.

## What must a triple satisfy?

In [the definition of fmtValid](FumitoryData.lean), $v$ consists of five nonnegative integer charges in the displayed order of $S$. Take $G$ from the three free keys and $E$ from the 43 paid keys. Write $M=\prod_s s^{v_s}$, $m=\lfloor\log_2 M\rfloor+1$, and $r=2^{m+1}/(3M)$. The first conditions are

$$\sum_s v_s\le22,\qquad r<1,\qquad
\sum_{q\in E}\nu_s(q+1)\le v_s\quad(s\in S).$$

For fixed $v,G$, each additional choice from $E$ multiplies the left sides of four inequalities by known positive factors.

* The [outside inequality](FumitoryOutside.lean) is $O(v,G)\prod_{q\in E}1/w(q)\le1$. Here $O$ is the left side of the [outside bound](../2026-12-27-fleabane/README.md) with $G$ removed from the discounts, divided by its upper bound. The keys 53503, 74623 and 184831 are absent from the discount set and their weights are one.
* For each binary table $j$ the [binary inequality](FumitoryBinary.lean) is $B_j(v,G)\prod_{q\in E}a_j(q)\le1$, where $a_j(q)=Y_j(q)\prod_s\mu_{j,s}^{\nu_s(q+1)}$. The initial value $B_j$ is the retained tail times the product of $Y_j$ over $G$, divided by $r(1+2^{-30})\prod_s\mu_{j,s}^{v_s}$. The charge bounds justify moving the selected rate powers through the denominator.

## Verification

[Independent arithmetic](check.py) checks the formulas on all eight free subsets and costs 0 through 22, with 184 outside and 552 binary comparisons. These are sample paid subsets. Lean proves the transfer for every admissible input.

The [audit](audit.py) covers 21 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 43 declarations including 35 theorem declarations with no omissions. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With FrangipaniComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
