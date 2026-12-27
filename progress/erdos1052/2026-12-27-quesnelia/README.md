# Erdős 1052 · Products with a prime just above twice the other

For prime products $e=pr$ with $r>2p$, the difference $r-p$ can be large even when $r-2p$ is small. This result adds a bound in terms of $r-2p$ to the [earlier count in terms of $r-p$](../2026-12-27-protea/README.md). At width cutoff 256, **at most $2^{172}$ exceptional exponents** lie in the two ranges combined.

## What counts as an exception

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is exceptional if some $n,S$ satisfying the assumptions give $4h+s>e+15$. See [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

## The combined count

For $U\ge8$, take all exceptional pairs with $u\le U$ and $e=pr$ for primes $p<r$. Use either row for which the offset $g$ satisfies the stated condition.

| Family | Offset | Condition |
|---|---|---|
| [Protea](../2026-12-27-protea/ProteaClose.lean) | $g=r-p$ | $u+g\le2U$, or $g\le2U$ on the lower side |
| [Quesnelia](QuesneliaCover.lean) with $r>2p$ | $g=r-2p$ | $u+g\le2U$, or $g\le2U$ on the lower side |

[**qsn_close**](QuesneliaCover.lean) counts each qualifying $e$ once, regardless of how many pairs or rows apply. There is no upper cutoff on $e$. The count is bounded by

$$
\bigl(2^{31}+320(U+1)(2U+1)\bigr)\,2^{\lceil25U/46\rceil}.
$$

At $U=256$ the new row includes $1\le r-2p\le512-u$ on either side and all $1\le r-2p\le512$ on the lower side. [**qsn_close_256**](QuesneliaCover.lean) proves the $2^{172}$ bound for the union.

## A single test modulo a power of two

For every integer $R\ge4$, each row of [QuesneliaDensity](QuesneliaDensity.lean) gives one set $E\subseteq[0,2^R)$ of at most $2^{31+f}$ residue classes. Round down unless a ceiling is shown.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|
| **qsn_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/9\rceil$ |
| **qsn_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil44R/45\rceil$ |

If $e\bmod2^R\notin E$, then **$4h+s\le e+15$** whenever any of the following holds.

- $s\le T$ and $u\le U$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ for primes $p\le r$ and $u\le U$. Take $g=r-p$ or, only when $r>2p$, $g=r-2p$. At least one permitted choice must satisfy $u+g\le G$ or both $2j\le e$ and $g\le G$.

The third case includes prime squares. [**qsn_at_256**](QuesneliaDensity.lean) specializes the new branch to $u\le256$, allowing positive offsets $r-2p$ through 512 on either side and through 768 on the lower side. It excludes at most $2^{231}$ classes modulo $2^{256}$, at most one in $2^{24}$ odd classes. More generally the fraction of odd classes excluded is at most $2^{-b}$ for $9(b+32)\le2R$ in the first row or $45(b+32)\le R$ in the second.

## Proof for the new family

Let $g=r-2p>0$. For integers $A\ge7$, $K\le A$ and $U\le2K$, put $H=A+K$. Assume $u\le U$ with either $u+g\le H$ or $g\le H$ on the lower side. For $p<2^A$, [qsn_small_log](QuesneliaFactors.lean) gives $s\le2A+1$.

Now let $p\ge2^A$. Set $x=2^{\lfloor e/2\rfloor}$, $B=2^u$, $t=2^{(g+1)/2}$ and $v=2^{(u+3)/2}$. Here $u$ and $g$ are odd. Failure supplies $C=1$ on the lower side or $C=B$ on the upper side and a quotient $q$ with $16q^2<Bpr$. [QuesneliaSigns](QuesneliaSigns.lean) reduces the powers to two signs $\sigma,\tau\in\{-1,1\}$ with

$$
x\equiv\sigma t\pmod p,\qquad tx^2\equiv\tau\pmod r.
$$

Combining the congruence at $p$ with $q\equiv1+B\pmod8$ gives an integer $z$ such that

$$
q+\sigma vt=1+B+2Ct^2+8pz.
$$

[Eliminating the quotient](QuesneliaEliminate.lean) using $2p\equiv-g\pmod r$ and the other sign gives $r\mid Y$ for

$$
Y=\left|\left(4C(t^3-\tau)-2\sigma vt^2-8gtz\right)^2-4tv^2\tau\right|.
$$

[Positivity](QuesneliaPositive.lean) follows directly when $\tau=-1$. For $\tau=1$ the lower side gives a difference of 16 modulo 32. On the upper side $8\max(z,0)<B$ forces the squared term to exceed $4tv^2$. The [size estimates](QuesneliaSize.lean) and [witness theorem](QuesneliaWitness.lean) give $|z|<2^{K+1}$ and $0<Y<2^{8A}$.

Each record stores $g,u$, four bits for the side and three signs, and $|z|$. At most [seven distinct prime divisors](QuesneliaFactors.lean) of $Y$ can be at least $2^A$, since eight would have product at least $2^{8A}$. For each possible $r$, the offset determines $p$. [QuesneliaCount](QuesneliaCount.lean) therefore gives at most $224(U+1)(H+1)2^K$ candidates.

For the combined count, take $K=\lceil25U/46\rceil$ and $A=2U-K$. Use [Oncidium's estimate](../2026-12-27-oncidium/OncidiumPower.lean) once for both families with $s\le2A+1$. The remaining terms have coefficients 96 and 224. For the [joint residue test](QuesneliaJoint.lean), decrease Protea's $A$ by one and increase its $K$ by one for the new family. This preserves $H$ and keeps the small-prime cases within $s\le T$. The [extra class count](QuesneliaBudget.lean) is at most $2^{22+f}$, which fits within the previous total allowance.

The independent check covered 708,422 synthetic congruences. Of these, 738 met the size condition, including all four sign pairs. It also checked 130,908 signed records and the parameter bounds through 5,000. None of these tests establishes an exceptional pair. A class count gives no distribution estimate among actual candidates. The general height estimate, cost bound and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 11 new modules and 47 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ProteaDensity` import with original upstream objects. It rechecked all 171 constants, including 158 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 47 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ProteaDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
