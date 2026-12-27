# Certifying the 43 paid rows

The theorem glx_complete in [GloxiniaComplete](GloxiniaComplete.lean) proves that [the concrete table](GloxiniaData.lean) satisfies gerValid for the entire ordered list of paid keys. It also certifies the eight products in the first row. This discharges the table hypothesis of [Geranium](../2026-12-27-geranium/README.md). The remaining task is to prove rejection at every admissible starting state.

## How the checks work

[Base checks](GloxiniaBase.lean) verify each weight and the three inclusion factors against their defining rational expressions. For each of the five labels $p$, the stored exponent $e$ satisfies $p^e\mid k+1$ and $p^{e+1}\nmid k+1$. The proof identifies that exponent with the corresponding entry of the factorization.

[Adjacent rows](GloxiniaLinks.lean) determine all the lower bounds. Each row stores three binary products, three joint products and the two products adjusted for the remaining 53 and 79 charges. If $a/b$ is the current factor and $u/v$ is the next product, the check for $n/d$ is

$$d>0,\qquad n(bv)=\min(a,b)ud.$$

With positive denominators this gives $n/d=\min(1,a/b)(u/v)$. At the end each product is one. Induction over the two equal-length lists establishes the meaning of every row, using the fact that all 43 keys are distinct.

## Verification

The [independent check](check.py) recomputes the table with exact rational arithmetic. The [audit](audit.py) checks 13 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 60 declarations including 36 theorem declarations with no omissions. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With GeraniumComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
