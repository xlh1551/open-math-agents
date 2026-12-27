# Covering all charge vectors by finite batches

[GypsophilaComplete](GypsophilaComplete.lean) reduces the middle-case bound $K\ge23$ to an explicit list of Boolean equalities and a coverage proof. The theorem gyp_complete applies under FiveNoFive.Data with $S=\{11,17,19,53,79\}$, $\nu_2(n)\ge17$, $\nu_{11}(n)\ne2$ and $4\nmid\nu_{11}(n)$. The batch results are hypotheses in this package.

## Exact starting states

[GypsophilaRates](GypsophilaRates.lean) represents each rate product over the common denominator $10^{6(p+q+r+s+t)}$. Here the five variables are the charges in the displayed order of $S$. [GypsophilaInputs](GypsophilaInputs.lean) proves that the resulting integer products initialize all four rational scores exactly. It also verifies the integer form of the three [common tests](../2026-12-27-goldenrod/README.md).

[GypsophilaStart](GypsophilaStart.lean) checks one vector by applying the ratio condition and the common tests, then calling the [paid search](../2026-12-27-geranium/README.md) on all eight free choices if necessary. A successful rejection excludes every feasible start for that vector.

A batch fixes $p$ and an inclusive interval for $q$. The three nested loops then cover all nonnegative $r,s,t$ within the remaining budget. The proof shows that covering all $p,q$ with $p+q\le22$ is enough. The list of intervals can therefore be chosen to manage memory without changing the mathematical test.

## Verification

The [independent check](check.py) enumerates 80,730 vectors and checks the initial fractions on 576 vector and subset pairs. Its counts after the ratio, joint, 53 and 79 comparisons are 47,215, 13,879, 9,904 and 7,148.

The [audit](audit.py) checks 13 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 43 declarations including 30 theorem declarations. The only excluded compiler helper was `gypTo._unsafe_rec`. The logical recursive definition and all proofs were replayed. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With GoldenrodComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
