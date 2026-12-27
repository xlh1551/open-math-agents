# Safe pruning for the 43 paid keys

[GazaniaComplete](GazaniaComplete.lean) proves that every feasible triple from [Fumitory](../2026-12-27-fumitory/README.md) has a feasible starting state. At each key, a feasible state remains feasible down at least one of two branches. The skip branch keeps the current scores and budgets. The inclusion branch pays all five charges, multiplies the outside score by $1/w(q)$ and multiplies each binary score by its credit $a_j(q)$. An inclusion needs enough budget at every label.

## Tests at a state

Write $L$ for the list still to process, $v$ for the remaining budgets, $o$ for the current outside score and $b_j$ for the three binary scores. For nonnegative factors, [the clipped product](GazaniaBounds.lean) $F_L(f)=\prod_{q\in L}\min(1,f(q))$ is a lower bound for the product over any selected subset. With $u_j(q)=a_j(q)/w(q)$, a feasible continuation requires

$$o\le1,\qquad b_j F_L(a_j)\le1,\qquad o b_j F_L(u_j)\le1.$$

[The charge bound](GazaniaCost.lean) also gives, for any label $s$ and $t\ge1$,

$$o b_j F_L(q\mapsto u_j(q)t^{\nu_s(q+1)})\le t^{v_s}.$$

The selected powers sum in the exponent to at most the remaining budget. The search uses this test for the primary table with $t=1000045/1000000$ at 53 and $t=1000040/1000000$ at 79. A strict failure rules out the entire branch. Equality is allowed.

The theorem gzn_complete would give $K\ge23$ under the middle-case hypotheses of Fumitory if every starting state were excluded. **The exhaustive exclusion is still open.**

## Verification

[Exact arithmetic tests](check.py) track 60 synthetic feasible continuations through all 43 rows. They cover 695 inclusions and 1,885 skips and end with all budgets spent and all scores equal to one.

The [audit](audit.py) checks 18 named proofs across three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [original import](original.log) and [fresh portable](fresh.log) builds give matching reports. [Kernel replay](kernel.log) checked 34 declarations including 25 theorem declarations with no omissions. Local builds used intermediate prerequisite modules selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the prerequisite packages. With FumitoryComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The unpacked archive was tested with that option.
