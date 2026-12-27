# Three tests that apply to every free subset

The [eight rows](GoldenrodData.lean) cover every subset of $\{7,127,8191\}$. Each row holds the constant parts of the outside and three binary scores. [GoldenrodFlags](GoldenrodFlags.lean) verifies the 32 fractions and proves that every free subset has a matching row.

## Eliminating the free choice from the first comparisons

Let $O_G$ and $B_G$ be the outside and primary binary factors in a row. For a charge vector $h$, let $m$ be the bit length of the product of the five label powers, $\lambda=160001/160000$, and $\mu(h)$ the primary rate product. In [GoldenrodComplete](GoldenrodComplete.lean), the ratio in the outside score cancels the one in the binary denominator, giving

$$o b_0 \cdot \lambda^m\mu(h)=O_G B_G.$$

Multiply $O_G B_G$ by each of the initial joint, 53-adjusted and 79-adjusted suffix bounds from [Gloxinia](../2026-12-27-gloxinia/README.md). [GoldenrodCuts](GoldenrodCuts.lean) proves common lower bounds $U,C,Z$ for the resulting products by integer comparisons across all eight rows.

The theorem gld_root proves that a feasible start requires

$$U\le D,\qquad C\le D (1000045/1000000)^{h_{53}},\qquad
Z\le D (1000040/1000000)^{h_{79}},\quad D=\lambda^m\mu(h).$$

A strict failure eliminates all eight free choices at once. The exhaustive verification of all remaining starts is still open here.

## Verification

An [independent calculation](check.py) checks all 32 coefficients and finds all three minima at the full free subset. The [audit](audit.py) checks 13 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 56 declarations including 21 theorem declarations with no omissions. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With GloxiniaComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
