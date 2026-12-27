# Erdős 1052 · Exceptional exponents with wider prime gaps

At width cutoff $U=256$, at most **$2^{172}$ distinct exceptional exponents** are products $e=pr$ of primes $p<r$ with $r-p\le256$. The same bound holds for the larger range below. [Oncidium](../2026-12-27-oncidium/README.md) gave the upper bound $2^{208}$ on the smaller range.

A second result extends the residue test modulo $2^{256}$ to gaps through 512 on either side and 768 when $2j\le e$. Its upper bound stays at **$2^{231}$ excluded classes**.

## Assumptions and notation

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular, $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\qquad s=\lfloor\log_2 e\rfloor,\qquad
j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is **exceptional** if some $n,S$ under these assumptions give $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

## Counting distinct exponents

For each integer $U\ge8$, [prt_close](ProteaClose.lean) bounds the size of the exact set of exponents $e=pr$ for primes $p<r$ admitting an exceptional pair with $u\le U$ and, writing $g=r-p$,

$$
u+g\le2U \quad\text{or}\quad (2j\le e \ \text{and}\ g\le2U).
$$

There is no upper cutoff on $e$. Each exponent counts once even if several divisors qualify. The count is at most

$$
\bigl(2^{31}+96(U+1)(2U+1)\bigr)\,2^{\lceil25U/46\rceil}.
$$

[prt_contains and prt_close_256](ProteaClose.lean) prove inclusion of the old range and the numerical bound above. On the narrower lower side with $3g\le U$, [onc_lower](../2026-12-27-oncidium/OncidiumClose.lean) still gives a stronger bound.

## Uniform residue tests

For every integer $R\ge4$, each row of [ProteaDensity](ProteaDensity.lean) supplies one set $E\subseteq[0,2^R)$ of size at most $2^{31+f}$. Round the parameters down except where a ceiling is shown.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|
| **prt_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/9\rceil$ |
| **prt_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil44R/45\rceil$ |

Whenever $e\bmod2^R\notin E$, the conclusion **$4h+s\le e+15$** holds under any of the following conditions.

- $s\le T$ and $u\le U$ for arbitrary $e$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ for primes $p\le r$, $u\le U$, and either $u+g\le G$ or both $2j\le e$ and $g\le G$.

Here prime squares are included. [prt_extends](ProteaJoint.lean) verifies that both tests cover the earlier product range since $2U\le G$. The fraction of odd classes excluded is at most $2^{-b}$ for $9(b+32)\le2R$ in the first row or $45(b+32)\le R$ in the second. In particular [prt_at_256](ProteaDensity.lean) uses the first row and excludes at most one in $2^{24}$ odd classes.

## Why the count improves

Take $A,K$ with $2A\ge3K+4$ and $U\le2K$. Let $H=A+K$. For distinct primes allow $u+g\le H$ or $g\le H$ on the lower side. When $p<2^A$, [prt_small_log](ProteaCount.lean) gives $s\le2A$ and [Oncidium's count](../2026-12-27-oncidium/OncidiumPower.lean) applies.

For $p\ge2^A$, write $B=2^u$, $D=2^g$, $X=2^{g/2+(u+3)/2}$ and take $C=1$ on the lower side or $C=B$ on the upper side. The [witness proof](ProteaWitness.lean) uses the two Myrtle congruences for a quotient $q$ with $16q^2<Bpr$.

$$
q+X\equiv1+B+2CD\pmod p,\qquad
Dq+X\equiv D(1+B)+2C\pmod r.
$$

Write $q+X=1+B+2CD+pz$ with signed $z$. Substituting in the second congruence and using $p=r-g$ gives

$$
r\mid Y,\qquad Y=\left|(D-1)(2C(D+1)-X)-gDz\right|.
$$

The key point is that $Y$ depends only on $g,u$, the side and $z$. [Elimination and nonvanishing](ProteaEliminate.lean) and the [size estimates](ProteaSize.lean) give $|z|<2^{K+3}$ and $0<Y<2^{4A}$. Four distinct prime divisors at least $2^A$ would have product at least $2^{4A}$. Thus [at most three](../2026-12-27-nandina/NandinaFactors.lean) primes can serve as $r$ for each record. Each gives at most one exponent $(r-g)r$.

[ProteaCount](ProteaCount.lean) counts the two sides and two signs separately, giving at most $96(U+1)(H+1)2^K$ candidates. Taking $K=\lceil25U/46\rceil$ and $A=2U-K$ balances the two estimates. The [residue count](ProteaBudget.lean) instead uses $A=\lfloor T/2\rfloor$ and $K=\lceil7R/10\rceil$ or $\lceil9R/10\rceil$ respectively. The extra candidates cost at most $2^{20+f}$ classes, which fits within the earlier bound when added to $(2^{30}+2^{22}+2^{13})2^f$.

The independent check tested 136,399 synthetic congruence examples, of which 35 met the size condition. It also checked 10,073 nonzero records and the parameter inequalities through 5,000. These tests do not establish the existence of any exceptional pair. Counts of residue classes give no distribution estimate among actual candidates. The general height estimate, the original cost bound and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 8 new modules and 33 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `OncidiumDensity` import with original upstream objects. It rechecked all 125 constants, including 114 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 33 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `OncidiumDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
