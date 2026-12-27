# The binary forest has odd cost at least 23 in the middle case on support 53

[The theorem haw_complete](HawthornComplete.lean) proves a lower bound for one branch of Erdős 1052. Assume `FiveNoFive.Data n S` and

$$S=\{11,17,19,53,79\},\qquad \nu_2(n)\ge17,\qquad
  \nu_{11}(n)\ne2,\qquad 4\nmid\nu_{11}(n).$$

All hypotheses of `FiveNoFive.Data` remain in force, including unitary perfection, the exact set of repeated odd primes, the exclusion of 5 and the residue and witness conditions. Let $T$ consist of the ordinary primes of $n$ reachable from an ordinary prime dividing $2^{\nu_2(n)}+1$, following edges $u\to v$ when $v\mid u+1$. Ordinary primes here exclude 2 and the primes in $S$. This is the binary forest, using the reachability construction credited in FiveBinarySeedForest to @tctx in Left to Solve PR #72340.

The conclusion counts the factors from $S$ in the shifted product, with multiplicity.

$$K=\sum_{s\in S}\nu_s\left(\prod_{q\in T}(q+1)\right)\ge23.$$

The theorem rules out $K\le22$ under these hypotheses. The existence question for larger costs and the full Erdős problem remain open in this work.

## From a hypothetical counterexample to the finite check

1. [Frangipani](../2026-12-27-frangipani/README.md) and [Fumitory](../2026-12-27-fumitory/README.md) use the same choice of terminals in four inequalities. A counterexample must produce five nonnegative charges with sum at most 22, a subset of the three free keys and a subset of the 43 paid keys.
2. [Gazania](../2026-12-27-gazania/README.md) proves when a branch cannot admit any feasible subset. [Geranium](../2026-12-27-geranium/README.md) proves the soundness of the integer search. [Gloxinia](../2026-12-27-gloxinia/README.md) certifies its paid rows. [Goldenrod](../2026-12-27-goldenrod/README.md) verifies all eight free choices and three comparisons that can reject an entire vector.
3. [Gypsophila](../2026-12-27-gypsophila53/README.md) verifies the starting fractions and the nested loops. Each batch fixes the charge at 11 and an inclusive interval for the charge at 17. The remaining coordinates run from zero through the unused budget.
4. [A](HawthornA.lean), [B](HawthornB.lean), [C](HawthornC.lean), [D](HawthornD.lean), [E](HawthornE.lean), [F](HawthornF.lean) and [G](HawthornG.lean) prove the 42 batch results by `decide +kernel`. [HawthornComplete](HawthornComplete.lean) proves that the intervals cover every affordable pair of leading coordinates, combines the results and rules out every feasible starting state. No table, search or coverage hypothesis remains in haw_complete.

## Cross-check and replay

An [independent integer search](check.py) reads the certified tables and enumerates the vectors using five dividers and a slack coordinate. It skips the three preliminary comparisons shared by all eight free choices. This tests the result by a second route. Lean does not use the [counts](independent.log) as evidence.

| Independent enumeration | Count |
|---|---:|
| Leading pairs | 276 |
| Vectors with total at most 22 | 80,730 |
| Vectors with ratio below one | 47,215 |
| Vector and free-subset pairs tested | 377,720 |
| Starts requiring branching | 3,406 |
| Branch points at cost 21 | 3,853 |
| Branch points at cost 22 | 73,251 |
| Feasible continuations | 0 |

The [Lean build](replay.log) and [axiom audit](audit.py) cover 46 named proofs in eight modules. The batch proofs use only propext. The [conclusion](HawthornComplete.audit.log) uses propext, Classical.choice and Quot.sound. A [separate kernel replay](kernel.log) checked 92 declarations including 91 theorem declarations with no omissions. The local build used intermediate prerequisites selected from signed sources.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the prerequisite chain by default. With GypsophilaComplete and its dependencies already on LEAN_PATH, `PREBUILT=1 bash verify.sh` rebuilds and replays just the eight modules in this folder.
