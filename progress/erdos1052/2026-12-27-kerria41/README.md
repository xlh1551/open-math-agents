# The binary forest has odd cost at least 14 on support 41

[The theorem kyr_complete](Kerria41Complete.lean) proves a lower bound in Erdős 1052. Assume `FiveNoFive.Data n S` and

$$S=\{11,17,19,41,79\},\qquad e=\nu_2(n)\ge17.$$

All the hypotheses of `FiveNoFive.Data` remain in force, including unitary perfection, the set of repeated odd primes, the exclusion of 5 and the residue and witness conditions. The bound applies to every permitted value of $\nu_{11}(n)$ and includes composite $e$.

Let $T$ be the set of ordinary prime divisors of $n$ reachable from an ordinary prime dividing $2^e+1$ by following $u\to v$ when $v\mid u+1$. Here ordinary primes exclude 2 and those in $S$. This binary forest uses the reachability construction credited to @tctx in Left to Solve PR #72340. The result counts the prime factors from $S$ in the shifted product with multiplicity.

$$K=\sum_{s\in S}\nu_s\left(\prod_{q\in T}(q+1)\right)\ge14.$$

The proof rules out every cost through 13 on this support. It supplies no upper bound on $e$ and leaves the full Erdős problem open.

## Proof outline

1. If $K\le13$, [Hebe](../2026-12-27-hebe41/README.md) forces two ordinary primes of size at least $2^{20}$ outside the forest for each repeated base. Uniqueness of their parents makes all ten distinct. Together with the five repeated bases they reserve at least 15 places in the [outside budget](../2026-12-27-heather41/README.md).
2. [Hibiscus](../2026-12-27-hibiscus41/README.md) certifies 328 outside prices. [Hellebore](../2026-12-27-hellebore41/README.md) supplies one binary price system. [Hydrangea](../2026-12-27-hydrangea41/README.md) makes both inequalities hold for the same set of terminals.
3. [Iberis](../2026-12-27-iberis41/README.md) turns a putative example into five nonnegative charges and two subsets. [Ixia](../2026-12-27-ixia41/README.md) and [Jasmine](../2026-12-27-jasmine41/README.md) justify discarding branches using exact integer comparisons. [Jacaranda](../2026-12-27-jacaranda41/README.md) verifies the 35 paid rows. [Jonquil](../2026-12-27-jonquil41/README.md) verifies all 16 subsets of the four free keys $7,31,127,8191$.
4. [Juniper](../2026-12-27-juniper41/README.md) reduces the conclusion to a list of passing tests covering every pair of first coordinates. The six batch files prove 34 tests with `decide +kernel`. [The assembly](Kerria41Complete.lean) proves coverage of all 105 pairs and eliminates the search hypotheses from the conclusion.

## Independent enumeration

The [integer search](check.py) enumerates charge vectors with a slack coordinate and skips the three common preliminary bounds. It therefore checks every free subset for all vectors whose ratio is below one. Lean does not rely on these [counts](independent.log).

| Quantity | Count |
|---|---:|
| Vectors with sum at most 13 | 8,568 |
| Vectors with ratio below one | 5,014 |
| Vector and free-subset pairs | 80,224 |
| Pairs requiring branching | 11,160 |
| Branch points | 178,054 |
| Feasible completions | 0 |

The 34 individual batch proofs use only propext. The [final theorem](Kerria41Complete.audit.log) uses propext, Classical.choice and Quot.sound.

## Verification

The [axiom audit](audit.py) covers 38 named statements. The [separate kernel replay](kernel.log) checks 76 declarations, including 75 theorem declarations. No declarations were omitted. The [final reports](Kerria41Complete.audit.log) use only the standard Lean axioms. The [independent check](check.py) can be run with Python 3.

Run `bash verify.sh` with the pinned sibling packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds prerequisites. With Juniper41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for this package. Local verification used a compact cache of earlier proofs, a fresh build of these modules and a separate kernel replay. The archive was unpacked and matched to the checked sources and reports.
