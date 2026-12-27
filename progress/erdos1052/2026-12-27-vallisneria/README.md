# Erdős 1052 · Positive and negative offsets in a prime factorization

Let $e=pr$ with $p$ prime. Under the restricted hypotheses below, [**vls_examples**](VallisneriaComplete.lean) proves that **one set of at most $2^{231}$ residue classes modulo $2^{256}$** suffices for the following two cases. Outside this set, $4h+s\le e+15$.

| Cofactor $r$ | Representation | Width difference |
|---|---|---|
| $19p-12$ | $19(p-1)+7$ | $u\le199$ |
| $3p-8$ | $3(p-1)-5$ | $u\le199$ |

[Urospermum](../2026-12-27-urospermum/README.md) gave $u\le189$ in the first row. The second row uses a negative offset. Either cofactor may be composite. For the first row, [**vls_data_nineteen**](VallisneriaPositive.lean) also proves the estimate **without any exceptional classes** if $p\ge2^{20}$ and $u\le13$.

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad
u=|e-2j|,\quad a=\lfloor\log_2 p\rfloor.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The lower side means $2j\le e$. A failure is a pair $(e,d)$ for which the hypotheses hold and $4h+s>e+15$.

## Which cofactors are covered at 256 bits?

The same exception bound holds for the entire [window](VallisneriaWindow.lean) in [**vls_at_256**](VallisneriaComplete.lean). Choose any nonnegative integers $m,t,b$ with $m,t<2^{b+1}$.

* For $r=m(p-1)+t$ and $t\ge7$, require $u+5b\le219$ and $2t+5b\le1378$. When $2j>e$, also require $2(t+u)+5b\le1378$.
* For $r+t=m(p-1)$ with $t,r\ge1$, require $u+2t+5b\le219$.

The table uses $b=4$ and $b=2$ respectively. Each row meets its width bound with equality at $u=199$. The proportion of all residue classes in the exceptional set is at most $2^{-25}$. This count implies no particular distribution for the exponents that arise from the hypotheses.

## A height estimate at arbitrary precision

For every integer $R\ge4$, each row below gives a single set $E$ modulo $2^R$ with $|E|\le2^{31+f}$. It retains the full [previous range](../2026-12-27-urospermum/README.md) for that row. [**vls_uniform** and **vls_uniform_wide**](VallisneriaDensity.lean) give the additional estimate below simultaneously for all the allowed parameters outside $E$.

| Window | $B$ | $f$ | Sufficient condition for $2^c\lvert E\rvert\le 2^{R-1}$ |
|---|---|---|---|
| Standard | $\lfloor 2R/5\rfloor$ | $\lceil 7R/9\rceil$ | $9(c+32)\le2R$ |
| Wide | $\lfloor 3R/5\rfloor$ | $\lceil 44R/45\rceil$ | $45(c+32)\le R$ |

The [rate bounds](VallisneriaRates.lean) allow any nonnegative integer $c$. For $31+f\ge R$ the exception bound can be vacuous.

Take $m,t<2^{b+1}$ and $2b+1+K=B$, with all four parameters nonnegative. The two [branches](VallisneriaWord.lean) give different values of $W$.

* **Positive offset**. Take $r=m(p-1)+t$, $t\ge7$, $W=u$, and $\max(u,t)\le a+K$. For $2j>e$ also require $u+t\le a+K$.
* **Negative offset**. Take $r+t=m(p-1)$ with $r,t\ge1$, $W=u+2t$, and $u+t\le a+K$.

The [conclusion](VallisneriaHeight.lean) is

$$
4h+\min(s+W,2a+2K+19)\le e+W+15.
$$

[**vls_full**](VallisneriaLog.lean) recovers $4h+s\le e+15$ when $W+5b\le2B+15$, since $s\le2a+b+2$. Beyond that sufficient width, the minimum still gives a height bound. For a positive offset, [**vls_data**](VallisneriaPositive.lean) proves the displayed inequality directly with $K=0$, without an exceptional set or any size restriction involving $b$.

At $R=256$ the standard window has $B=102$. If $s\le1177$, the previous range already covers $u\le256$. Otherwise $1178\le s\le2a+b+2$ implies $2(a+K)\ge1378-5b$. This yields the explicit 256-bit tests above.

## How the proof uses the height

Suppose the minimum estimate fails. Then $4h+s>e+15$. The [height calculation](VallisneriaGrade.lean) uses the integer $\ell$ with $2\ell+4h=e+u+4$ and the earlier bound $q<2^\ell$ for the associated quotient. Write $P=p2^K$, $T=2^t$, and $D=2^u$. In the positive branch $\ell\le a+K+3$, so $q<8P$. In the negative branch $\ell+t\le a+K+3$, so $Tq<8P$.

When $e\ge64R$, set $C=1$ on the lower side and $C=D$ on the upper side. At a failure $t,u$ are odd. Write $F=2^{\lfloor t/2\rfloor+(u+3)/2}$. In each case the two possible pairs are $(Q+F,A)$ and $(Q,A+F)$.

| Offset | $Q$ | $A$ | Modulus of the congruence |
|---|---|---|---|
| Positive | $q$ | $1+D+TC$ | $8p$ |
| Negative | $Tq$ | $T(1+D)+C$ | $p$ |

For the positive offset, Urospermum rules out equality. The [new size argument](VallisneriaPositive.lean) uses $F\le D+T\le A$ to bound the absolute difference strictly below $8P$ even when $Q+F$ is large. At $K=0$ the congruence modulo $8p$ then gives a contradiction.

For the [negative offset](VallisneriaMod.lean), multiplying the partner equation by $T$ clears the shift. The identity $e+t=2N$ for $N=\lfloor p/2\rfloor(r+m)$ gives $2^N\equiv\pm1\pmod p$. [Equality is impossible](VallisneriaExclusion.lean) by parity on the lower side. On the upper side the earlier quotient bound gives $q>4D$, so $Tq>4TD\ge A+F$. The [size proof](VallisneriaNegative.lean) uses $TD\le P$. Here the congruence is only modulo $p$, so this argument gives no direct exclusion at $K=0$.

Both branches now give an absolute difference $pc$ with $0<c<2^{K+3}$. In the [residue reconstruction](VallisneriaCodes.lean) for a negative offset, write $M=2^R$ and $z=p\bmod M$. The image

$$
z\big(m(z-1)+(M-(t\bmod M))\big)\bmod M
$$

recovers $e\bmod M$ without truncating a negative difference in natural-number arithmetic. The [word construction](VallisneriaWord.lean) clips the width at $2R$ and encodes the side, sign, orientation and residue of $d-1$. The [combined count](VallisneriaCount.lean) uses only the indices $2b+1\le B$. There are at most $\lfloor(B+1)/2\rfloor$ such indices per sign. Thus the two signs together fit the existing $B+1$ allowance. The [union](VallisneriaJoint.lean) retains the earlier exceptions, including all $e<64R$.

## Arithmetic checks and scope

The [Python checks](check.py) exercise 37,408 nonzero reconstructions in all 16 combinations of offset, side, sign and orientation. They also test 24,532 window endpoints. The 703 synthetic equalities lack the forest hypotheses used to exclude equality.

For two examples with large prime cofactors, put $X=3^{374}$, $p=1+12AX$ and $r=1+6z$.

| $A$ | $z$ | $r$ | $s$ | Test width |
|---|---|---|---|---|
| 1625461 | $1+38AX$ | $19p-12$ | 1238 | 197, lower side |
| 756172 | $6AX-1$ | $3p-8$ | 1233 | 199, upper side |

In the first row the earlier product test fails even at $K=93$. In the second, the smallest positive offset modulo $p-1$ is $p-6$, too large for the earlier standard window. These comparisons concern the parameters only. They establish neither the existence of admissible data nor avoidance of the exceptional set.

For each prime certificate with $F=\ell^k\mid N-1$ and $F>\sqrt N$, the witness has order divisible by $F$ modulo every prime divisor of $N$, by the two modular tests in the script. For $z$ in the second row, a determinant-one matrix has order dividing $z+1$ modulo each prime divisor $v$ of $z$. The determinant test rules out order dividing $(z+1)/3$, so $X$ divides the order. Hence $X\mid v(v^2-1)$. As $v\ne3$, one of $v-1,v+1$ is divisible by $X$. This forces $v\ge X-1>\sqrt z$.

The general composite case and large lower-side widths remain open. These restricted estimates do not resolve Erdős 1052.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 15 new modules and 39 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `UrospermumComplete` import with original upstream objects. It rechecked all 175 constants, including 161 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 39 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `UrospermumComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
