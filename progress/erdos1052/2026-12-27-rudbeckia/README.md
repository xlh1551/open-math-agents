# Erdős 1052 · Products with a prime just below twice the other

Let $e=pr$ with primes $p<r<2p$ and put $g=2p-r$. Two bounds now include this family along with [Quesnelia's earlier ranges](../2026-12-27-quesnelia/README.md). At width difference $u\le256$ the new conditions are as follows.

| What is counted | New condition | Upper bound for the union |
|---|---|---|
| Exceptional exponents | $u+2g\le281$ | $2^{172}$ distinct exponents |
| Excluded classes modulo $2^{256}$ | $u+2g\le361$ | $2^{231}$ residue classes |

The width difference is odd, so the largest possible value here is 255. The first row allows offsets through 13 at every such width and through 140 at $u=1$. The second allows offsets through 53 and 180 respectively. See [rdk_close_256](RudbeckiaCover.lean) and [rdk_full_close_256 and rdk_at_256](RudbeckiaDensity.lean).

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is exceptional if some $n,S$ under these hypotheses give $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

## Counting distinct exponents

For $U\ge8$, set $K=\lceil25U/46\rceil$. Consider exceptional pairs with $u\le U$ and $e=pr$ for primes $p<r$. Include an exponent if at least one of these conditions holds.

- With $g=r-p$, either $u+g\le2U$ or $g\le2U$ on the lower side.
- With $r>2p$ and $g=r-2p$, either $u+g\le2U$ or $g\le2U$ on the lower side.
- With $r<2p$ and $g=2p-r$, we have $u+2g\le2K+1$.

[**rdk_close_sharp**](RudbeckiaCover.lean) gives an exact set of these exponents of size at most

$$
\bigl(2^{31}+320(U+1)(2U+1)+224(U+1)(K+1)\bigr)2^K.
$$

There is no upper cutoff on $e$. Each exponent counts once even if multiple conditions or divisors qualify. Replacing $K+1$ by $2U+1$ gives the simpler bound $(2^{31}+544(U+1)(2U+1))2^K$ in **rdk_close**.

## Uniform residue tests

For each $R\ge4$, each row of [RudbeckiaDensity](RudbeckiaDensity.lean) supplies one set $E\subseteq[0,2^R)$ of size at most $2^{31+f}$. Round down unless a ceiling is indicated.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $K$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **rdk_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/10\rceil$ | $\lceil7R/9\rceil$ |
| **rdk_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil9R/10\rceil$ | $\lceil44R/45\rceil$ |

Whenever $e\bmod 2^R\notin E$, the conclusion **$4h+s\le e+15$** holds under any of these conditions.

- $s\le T$ and $u\le U$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ with primes $p\le r$ and $u\le U$. Take $g=r-p$ or, only if $r>2p$, $g=r-2p$. Some permitted choice satisfies $u+g\le G$ or both $2j\le e$ and $g\le G$.
- $e=pr$ with primes $p<r<2p$, $u\le U$ and $u+2(2p-r)\le2K+1$.

[The joint proof](RudbeckiaJoint.lean) preserves the previous branches, including squares. The [extra class count](RudbeckiaBudget.lean) is at most $2^{20+f}$. The fraction of odd classes excluded is at most $2^{-b}$ when $9(b+32)\le2R$ in the first row or $45(b+32)\le R$ in the second. At $R=256$ the first row excludes at most one in $2^{24}$ odd classes.

## Proof of the new case

Suppose $p<r<2p$, $g=2p-r$ and $u+2g\le2K+1$. Take $A\ge7$ with $K\le A$. If $p<2^A$, then $e<2^{2A+1}$. This puts $s\le2A$ within the earlier count for small exponents.

For $p\ge2^A$ write $x=2^{\lfloor e/2\rfloor}$, $t=2^{\lfloor g/2\rfloor}$, $B=2^u$ and $v=2^{(u+3)/2}$. Set $C=1$ on the lower side and $C=B$ on the upper side. A failure supplies a quotient $q$ with $16q^2<Bpr$. The [two signs](RudbeckiaSigns.lean) satisfy

$$
tx\equiv\sigma\pmod p,\qquad x^2\equiv\tau t\pmod r,\qquad \sigma,\tau\in\{-1,1\}.
$$

The first congruence and the quotient relation give an integer $z$ with

$$
t^2(q-1-B)+\sigma vt-2C=pz.
$$

Using $2p\equiv g\pmod r$ and the second sign, [RudbeckiaEliminate](RudbeckiaEliminate.lean) shows $r\mid Y$ for

$$
Y=\left|\left(4C(\tau t^3-1)+2\sigma vt-gz\right)^2-4\tau t^5v^2\right|.
$$

The [nonvanishing proof](RudbeckiaPositive.lean) splits into four cases. For $\tau=-1$ it follows from strict positivity. For $\tau=1$ on the lower side, $z\equiv2\pmod4$ separates the two terms modulo 8. On the upper side [the Halesia estimate](RudbeckiaEndpoint.lean) yields $q>8B$, hence $0<8z<vt^2$. At $g=1$ this separates $(2\sigma v-z)^2$ from $4v^2$. The condition $e\equiv1\pmod6$ rules out $g=3$. For the remaining odd offsets $g\ge5$, the expression being squared exceeds $vt^3$ and $t\ge4$.

The [size bounds](RudbeckiaSize.lean) and [witness proof](RudbeckiaWitness.lean) give $|z|<2^{K+1}$ and $0<Y<2^{8A}$. Thus [at most seven distinct prime divisors](../2026-12-27-quesnelia/QuesneliaFactors.lean) of $Y$ can be at least $2^A$. Each possible $r$ fixes $p=(r+g)/2$. [RudbeckiaCount](RudbeckiaCount.lean) uses $g\le K$, $u\le U$, four bits for the side and three signs, and the magnitude of $z$. This gives $224(U+1)(K+1)2^K$ candidates. Taking $A=2U-K$ in the fixed-width theorem allows all three families to share the earlier count for small exponents.

The independent check tested 273,356 synthetic congruences. Of these, 55 lower and 5 upper examples met the extra size conditions. It tested 185,016 signed records, including 34,908 meeting the restrictions for nonvanishing, and checked the bounds through 5,000. These checks establish no actual exceptional pair. Counts of classes give no frequency estimate among candidates. The general height estimate, cost bound and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 11 new modules and 47 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `QuesneliaDensity` import with original upstream objects. It rechecked all 179 constants, including 168 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 47 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `QuesneliaDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
