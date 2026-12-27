# An exact integer search for the paid subset

[GeraniumComplete](GeraniumComplete.lean) proves that the Boolean procedure gerRun cannot reject a feasible state. The result applies to any remaining list with a certified table and correctly represented inputs. On the empty list it tests the four final scores. Otherwise it checks the [Gazania bounds](../2026-12-27-gazania/README.md), then rejects only when both the skip and inclusion branches fail. An over-budget inclusion fails immediately.

## What the certificate requires

* [GeraniumPairs](GeraniumPairs.lean) represents a rational $x$ by natural numbers $n,d$ with $d>0$ and $n/d=x$. Unreduced pairs suffice. All comparisons use exact cross products.
* [GeraniumRows](GeraniumRows.lean) relates each row to its key and the entire suffix beginning at that key. It checks the outside weight, five charges, two adjusted lower bounds and three sets of inclusion factors and lower bounds. The recursive predicate gerValid also checks that the table and key list end together.
* [GeraniumChecks](GeraniumChecks.lean) proves that no feasible continuation fails any of the nine comparisons. Strict inequalities ensure that equality never causes rejection.

The theorem ger_complete reduces the middle-case bound $K\ge23$ to two remaining obligations. One must certify the actual table for all 43 keys and supply correctly encoded, rejected inputs for all admissible charge vectors and free subsets. **This package proves the procedure sound. Those concrete obligations remain open here.**

## Verification

The [independent check](check.py) compares the integer procedure with exhaustive subset enumeration in 162 synthetic cases of up to eight rows. Both methods give 45 feasible and 117 rejected cases, including tests with unreduced fractions.

The [audit](audit.py) checks 14 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 127 declarations including 56 theorem declarations. It excludes only the partial compiler helpers `gerValid._unsafe_rec` and `gerRun._unsafe_rec`. Both logical recursive definitions and all proofs were replayed. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With GazaniaComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
