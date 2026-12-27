# Ten large ordinary primes outside the binary forest on support 41

[The theorem hbe_complete](Hebe41Complete.lean) concerns the five repeated odd primes $S=\{11,17,19,41,79\}$ in Erdős 1052. Assume `FiveNoFive.Data n S`, including unitary perfection and its other hypotheses, and $\nu_2(n)\ge17$. Let $T=$ `sourceForest n S 2` be the binary forest and let $K=$ `oddCost S T` count, with multiplicity, the factors from $S$ in $\prod_{q\in T}(q+1)$.

If $K\le13$, then **at least ten distinct primes** $p\mid n$ satisfy

$$p\ge 2^{20},\qquad p\notin S,\qquad p\notin T.$$

This is a necessary condition on the low-cost cases. Proving $K\ge14$ would also require ruling out configurations that meet this condition.

## Why each base accounts for two primes

1. [The exponent bounds](Hebe41Range.lean) leave at most 82 odd primes outside $T$. Write $\nu_s(n)=2^j u$ with $u$ odd. For every $s\in S$, the factor $x+1$ with $x=s^{2^j}$ divides $s^{\nu_s(n)}+1$. The proof gives $9\le j<89$, with $j\ge13$ at $s=19$.
2. [The modular calculation](Hebe41Mod.lean) uses multiplicative order to restrict an ordinary divisor $q$ to $q=1+3\cdot2^{j+1}i$. Below $2^{20}$ only 12289, 147457 and 307201 survive divisibility testing. [The factor argument](Hebe41Root.lean) excludes them because their successors contain 5, 4337 or the factor 7 already used by 13.
3. If there is only one odd prime divisor $q$ of $x+1$, the shift is exactly $2q$. Then $q+1=(x+3)/2$. No $p^2$ with $p\in S$ divides $x+3$. If every ordinary divisor of $q+1$ were small, [the resulting bound](Hebe41Child.lean) would give $x+3\le4(\prod S)(2^{20})^{82}<11^{512}\le x$.
4. An ordinary prime has a unique parent among the shifted prime powers. [The disjointness proof](Hebe41Complete.lean) applies this fact at most twice to recover the original base $s$, so the five contributions cannot overlap.

## Verification

The [independent check](check.py) uses integer modular exponentiation for 396 base-height pairs, 1,980 square exclusions and 2,747 small candidates, including composites. The [Lean audit](audit.py) covers 24 named statements in five modules. The [kernel replay](kernel.log) checked 62 declarations including 53 theorem declarations. It excludes only the compiler-generated partial implementation `FiveSeedForest.hbeMod._unsafe_rec`. The modular proofs use `decide +kernel`. The [final theorem](Hebe41Complete.audit.log) uses only propext, Classical.choice and Quot.sound.

Run `bash verify.sh` alongside the pinned, dated prerequisite packages with Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. For a local replay with HawthornComplete and its imports already built, run `PREBUILT=1 bash verify.sh`. Local verification used a compact cache of earlier proofs, including the signed theorem bodies for `crd_bound` and `dgt_19`. The [full script](verify.sh) rebuilds all prerequisites by default.
