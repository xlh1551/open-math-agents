# Erdős 1052 · Products just above odd multiples of a prime

Suppose $e=pr$ with primes $p,r$ and $r=mp+g$ for an odd integer $m\ge3$ and a positive integer $g$. The new bounds depend on $w=m+g-1$. There is no upper cutoff on $e$.

At width difference $u\le256$ we can take **all 15 odd multipliers from 3 through 31 together**. Each bound below also includes the corresponding [Rudbeckia ranges](../2026-12-27-rudbeckia/README.md).

| What is counted | Either side | Additional lower-side allowance | Upper bound for the union |
|---|---|---|---|
| Distinct exceptional exponents | $u+w\le512$ | $w\le512$ | $2^{170}$ |
| Excluded classes modulo $2^{256}$ | $u+w\le768$ | $w\le768$ | $2^{231}$ |

For example, when $m=31$, the first row admits every positive even $g\le226$ throughout this width range and up to 482 on the lower side. See [sld_close_256](SolidagoCover.lean) and [sld_full_close_256 and sld_at_256](SolidagoDensity.lean).

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is exceptional if some $n,S$ under these hypotheses give $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

## Distinct exponents

For $U\ge8$, let $K=\lceil25U/46\rceil$, $A=2U-K$ and

$$
c(T,U)=\left\lceil\frac{5}{18}\left\lfloor\frac{\max(0,T+U-12)}{2}\right\rfloor\right\rceil.
$$

Start with the earlier exponents in [RdkClose](../2026-12-27-rudbeckia/RudbeckiaCover.lean). Add exceptional pairs with $u\le U$ and one of the 15 multipliers above. Require $u+w\le2U$ on either side, relaxed to $w\le2U$ on the lower side. [**sld_close_sharp**](SolidagoCover.lean) counts each qualifying exponent once, even if it has several witnesses. The size of this union is at most

$$
2^{31+c(2A+4,U)}+1819(U+1)(2U+1)2^K.
$$

Here $c(2A+4,U)\le K$. At $U=256$, $K=140$ and $A=372$ give $c=138$. The first term is then $2^{169}$ and the second is smaller than $2^{168}$. Retaining the exact rounding improves the previous $2^{172}$ ceiling while including all 15 new families.

For **any fixed odd $m\ge3$**, use $u\le U$ and the condition $u+w\le G$ or $w\le G$ on the lower side. For any natural $U,G$, put $K=\lceil U/2\rceil$, $A=7+K+G$ and $T=2A+m-1$. [**sld_fixed**](SolidagoFamily.lean) gives a finite set consisting exactly of the exceptional exponents in this family, of size at most

$$
2^{31+c(T,U)}+5m^2(U+1)(A+K+1)2^K.
$$

## Uniform residue tests

For each $R\ge4$, each row of [SolidagoDensity](SolidagoDensity.lean) supplies one set $E\subseteq[0,2^R)$ of size at most $2^{31+f}$. Round down unless a ceiling is indicated.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $K$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **sld_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/10\rceil$ | $\lceil7R/9\rceil$ |
| **sld_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil9R/10\rceil$ | $\lceil44R/45\rceil$ |

Whenever $e\bmod 2^R\notin E$, the conclusion **$4h+s\le e+15$** holds under any of these conditions.

- $s\le T$ and $u\le U$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ with primes $p\le r$ and $u\le U$. Take $g=r-p$ or, only if $r>2p$, $g=r-2p$. Some permitted choice satisfies $u+g\le G$ or both $2j\le e$ and $g\le G$.
- $e=pr$ with primes $p<r<2p$, $u\le U$ and $u+2(2p-r)\le2K+1$.
- $e=pr$ with $u\le U$ and $r=mp+g$ for one of the 15 odd multipliers and $g>0$. Require $u+w\le G$ or both $2j\le e$ and $w\le G$.

In the two rows take $A=\lfloor23R/10\rfloor$ and $A=\lfloor141R/50\rfloor$ respectively. The [combined proof](SolidagoJoint.lean) uses thresholds $A-2,K+2$ for these extra cases. This preserves their sum and puts the smaller exponents under the existing cutoff since $2(A-2)+4=2A$. [SolidagoBudget](SolidagoBudget.lean) bounds the added classes by $2^{26+f}$. The fraction of odd classes excluded is at most $2^{-b}$ when $9(b+32)\le2R$ in the first row or $45(b+32)\le R$ in the second. At $R=256$ the first row excludes at most one in $2^{24}$ odd classes.

## Why the count is finite

Use $A\ge7$, $K\le A$, $U\le2K$ and $G\le A+K$. For $p<2^A$ and $m+1\le2^b$, [SolidagoFactors](SolidagoFactors.lean) gives $s\le2A+b-1$. For all 15 multipliers take $b=5$. The earlier bounded range then needs to be counted just once.

For $p\ge2^A$, write $x=2^{\lfloor e/2\rfloor}$, $t=2^{w/2}$, $B=2^u$, $H=2^{(u+1)/2}$, and $C=1$ on the lower side or $C=B$ on the upper side. Both primes are odd, so $g$ and $w$ are even. [SolidagoPowers](SolidagoPowers.lean) gives

$$
x\equiv t\pmod p,\qquad t x^m\equiv1\pmod r.
$$

A failure provides a quotient $q$ with $16q^2<Bpr$. Its congruences give a signed integer $z$ with

$$
q+2Ht=1+B+2Ct^2+8pz.
$$

Choose $Z\le m$ with $m+1\le64Z^2$. The [magnitude estimate](SolidagoMagnitude.lean) gives $|z|<Z2^K$. Put $J=mC$, $W=mH$, $L=Jt^2-Wt-4gz$. The quotient relation modulo $r$ gives $Jx^2\equiv Wx+L$. Define

$$
S_0=2,\qquad S_1=W,\qquad S_{i+2}=WS_{i+1}+JL S_i.
$$

Modulo $r$, $S_i$ is the sum of the $i$th powers of $Jx$ and $W-Jx$. Their product is $-JL$. Thus [eliminating $x$](SolidagoEliminate.lean) gives $r\mid Y$ for

$$
Y=\left|J^m-tS_m+t^2(-L)^m\right|.
$$

[Nonvanishing](SolidagoPositive.lean) is essential. On the lower side $J$ is odd and $t$ even. On the upper side the bound $4\max(z,0)<mB$ gives $L\ge J>0$. Now $S_m\ge0$ and the negative last term dominates $J^m$ since $m$ is odd and $t\ge4$. The [growth](SolidagoGrowth.lean) and [coefficient](SolidagoSize.lean) estimates give $Y<2^{5mA}$.

Each record therefore gives at most $5m$ prime choices for $r\ge2^A$, each fixing $p=(r-g)/m$. [SolidagoCount](SolidagoCount.lean) stores $g=2i$ with $i<\lfloor(A+K)/2\rfloor$ since $g\le A+K-2$. It stores $u=2j'+1$ with $j'<\lfloor(U+1)/2\rfloor$. These two restrictions absorb the four choices for side and sign, giving at most $5mZ(U+1)(A+K+1)2^K$ exponents. Take $Z=m$ for a single arbitrary multiplier or $Z=1$ for the 15 multipliers. [Their sum](SolidagoMany.lean) gives coefficient $5(3+5+\cdots+31)=1275$. The earlier families contribute 544.

The arithmetic check tested 279,364 synthetic congruences, of which 116 met the size conditions, and 39,144 signed records. It checked the bounds through 5,000. No actual exceptional pair is established. Counts of classes give no frequency estimate among candidates. The unrestricted height estimate, cost bound and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 16 new modules and 55 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `RudbeckiaDensity` import with original upstream objects. It rechecked 219 constants, including all 198 theorem declarations, omitting one compiler-generated partial recursion helper. These totals include generated declarations. The axiom reports cover the 55 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `RudbeckiaDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
