# A reserve of fifteen on support 41

[The theorem hth_complete](Heather41Complete.lean) continues the [ten-prime bound](../2026-12-27-hebe41/README.md) for Erdős 1052. Assume `FiveNoFive.Data n S`, $S=\{11,17,19,41,79\}$ and $e=\nu_2(n)\ge17$. Let $T=$ `sourceForest n S 2`, assume $K=$ `oddCost S T` is at most 13, and write $m=e+1-\mathrm{charge}(T,2)$.

[Select](Heather41Select.lean) removes the ten largest ordinary prime divisors of $n$ outside $T$. The remaining set $W$ is closed under ordinary successors, since every odd prime dividing $q+1$ is smaller than the odd prime $q$. The five repeated primes and the ten removed primes consume at least fifteen places. In particular, with $v=\sum_{q\in W}\mathrm{branchCost}(q)$,

$$v+15\le m.$$

[Reserve](Heather41Reserve.lean) bounds the loss in the product $R(V)=\prod_{q\in V}q/(q+1)$. Removing the largest $k$ ordinary primes, all at least $2^h$ with $h>0$, leaves a lower bound for the original product of $(1-k/2^h)R(W)$. At $k=10$, $h=20$ the factor is $524283/524288$. Neither 31 nor 61 needs to be removed separately.

[Complete](Heather41Complete.lean) combines the bounds for the same set $W$. Write $r=$ `csmRatio m (aubOdd S T)` and $U=$ `csmU false`. Every rate $\ell\ge1$ and lower bound $z\le\ell^v R(W)$ satisfy

$$\ell^{15}\frac{524283}{524288}\,r z \le \ell^m U.$$

This supplies the budget and product comparison for a finite search. It leaves open the exclusion of costs 12 and 13.

## Verification

The [independent arithmetic checks](check.py) test 652 synthetic sets at three rational rates each. The [Lean audit](audit.py) covers 11 named statements in three modules. A [separate kernel replay](kernel.log) checks 19 declarations including 17 theorem declarations, with no omissions. The [conclusion](Heather41Complete.audit.log) uses propext, Classical.choice and Quot.sound.

Run `bash verify.sh` beside the pinned prerequisite packages with Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The default rebuilds the earlier packages. The local checks used a compact cache of prior proofs. With Hebe41Complete and its dependencies on LEAN_PATH, run `PREBUILT=1 bash verify.sh` to rebuild and recheck these three modules.
