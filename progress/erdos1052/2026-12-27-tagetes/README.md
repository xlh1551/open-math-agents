# Erdős 1052 · One bound for multipliers 1 through 31

Write $e=pr$ with primes $p,r$ and $r=mp+g$, where $1\le m\le31$ and $g>0$. Put $w=m+g-1$. For $u\le256$, [TagetesAll](TagetesAll.lean) gives these two results in the restricted case below. There is no upper cutoff on $e$.

| Theorem | Either side | Additional lower-side allowance | What the bound counts |
|---|---|---|---|
| **tgt_all_256** | $u+w\le512$ | $w\le512$ | At most $2^{170}$ distinct exceptional exponents |
| **tgt_at_256** | $u+w\le768$ | $w\le768$ | At most $2^{231}$ excluded classes modulo $2^{256}$ |

Each row uses one set for all 31 multipliers. For example, at $m=16$ the first row allows $g\le241$ throughout the width range and $g\le497$ on the lower side. The proof adds $m=4,6,\ldots,30$ to the [earlier families](../2026-12-27-solidago/README.md).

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
c(T,U)=\left\lceil\frac{5}{18}\left\lfloor\frac{\max(0,T+U-12)}2\right\rfloor\right\rceil.
$$

[**tgt_close_sharp**](TagetesCover.lean) constructs the exact set of exponents in **TgtClose**. This is the union of [SldClose](../2026-12-27-solidago/SolidagoCover.lean) and the exponents admitting an exceptional pair with one of the 14 new multipliers, $u\le U$, and either $u+w\le2U$ or both $2j\le e$ and $w\le2U$. Its size is at most

$$
2^{31+c(2A+4,U)}+3604(U+1)(2U+1)2^K.
$$

At $U=256$ we have $K=140$, $A=372$ and $c=138$. The first term is $2^{169}$. The second is smaller than $2^{169}$ since $3604\cdot257\cdot513<2^{29}$. This union also retains the earlier cases with $p<r<2p$ and $u+2(2p-r)\le281$. The first row of the table gives containment in this set. An exponent counts once even when several multipliers or divisors qualify.

[**tgt_fixed**](TagetesFamily.lean) also works for every fixed even $m\ge4$ with $8\nmid m$ and for $m=8,16,24$. Take any natural numbers $U,G$ and require $u\le U$ and either $u+w\le G$ or both $2j\le e$ and $w\le G$. Here set $K=\lceil U/2\rceil$, $A=7+K+G$ and $T=2A+m-1$. The exact set of exceptional exponents in this family has size at most

$$
2^{31+c(T,U)}+20m^2(U+1)(A+K+1)2^K.
$$

## Uniform residue tests

For each $R\ge4$, each row of [TagetesDensity](TagetesDensity.lean) supplies one set $E\subseteq[0,2^R)$ of size at most $2^{31+f}$. Round down unless a ceiling is indicated.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $K$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **tgt_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/10\rceil$ | $\lceil7R/9\rceil$ |
| **tgt_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil9R/10\rceil$ | $\lceil44R/45\rceil$ |

Whenever $e\bmod 2^R\notin E$, the conclusion **$4h+s\le e+15$** holds under any of these conditions.

- $s\le T$ and $u\le U$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ with primes $p\le r$ and $u\le U$. Take $g=r-p$ or, only if $r>2p$, $g=r-2p$. Some permitted choice satisfies $u+g\le G$ or both $2j\le e$ and $g\le G$.
- $e=pr$ with primes $p<r<2p$, $u\le U$ and $u+2(2p-r)\le2K+1$.
- $e=pr$ with primes $p,r$, $u\le U$ and $r=mp+g$ for $3\le m\le31$ and $g>0$. Require $u+w\le G$ or both $2j\le e$ and $w\le G$.

In the two rows take $A=\lfloor23R/10\rfloor$ and $A=\lfloor141R/50\rfloor$ respectively. The [combined proof](TagetesJoint.lean) uses thresholds $A-2,K+2$ for these extra cases. This preserves their sum and puts the smaller exponents under the existing cutoff since $2(A-2)+4=2A$. [TagetesBudget](TagetesBudget.lean) bounds the classes added for the 14 even multipliers by $2^{28+f}$. The fraction of odd classes excluded is at most $2^{-b}$ when $9(b+32)\le2R$ in the first row or $45(b+32)\le R$ in the second. At $R=256$ the first row excludes at most one in $2^{24}$ odd classes.

## Why the even multipliers work

For $m$ even and $g$ odd put $t=2^{w/2}$, $x=2^{\lfloor e/2\rfloor}$, $B=2^u$, $H=2^{(u+1)/2}$ and $C=1$ on the lower side or $B$ on the upper side. Both [signs](TagetesPowers.lean) can vary. They satisfy

$$
x\equiv\sigma t\pmod p,\qquad
t x^m\equiv\tau\pmod r,\qquad \sigma,\tau\in\{-1,1\}.
$$

A failure gives a quotient $q$ with $16q^2<Bpr$ and a signed integer $z$ with $q+\sigma 2Ht=1+B+2Ct^2+8pz$. Write $D=\gcd(m,4)$, $k=m/D$, $J=kC$, $W=kH$ and

$$
L=Jt^2-\sigma Wt-(4/D)gz.
$$

Then $Jx^2\equiv Wx+L\pmod r$. Define $S_0=2$, $S_1=W$ and $S_{i+2}=W S_{i+1}+JL S_i$. The [elimination step](TagetesEliminate.lean) gives $r\mid P_m(\tau t)$, where

$$
P_i(y)=J^i-yS_i+y^2(-L)^i.
$$

### Why the multiple is nonzero

On the upper side, $4\max(z,0)<mC$ implies $L\ge J+W$. The [upper estimate](TagetesPositive.lean) gives $0\le S_m\le2L^m$, so $P_m(\tau t)>0$ since $t\ge4$ and $m$ is even.

On the lower side $J=k$. If $8\nmid m$ then $J$ is odd, so $P_m(\tau t)$ is odd. For the other three multipliers the [doubling identities](TagetesDouble.lean) give

$$
P_{2d}(y)=(J^d+y(-L)^d)^2-yS_d^2,\qquad
P_{2d}(v^2)=P_d(v)P_d(-v).
$$

Suppose $P_{2d}(y)=0$ and $|y|=2^a$ with $a>0$. Here $W\ge2J>0$. If $-L\le J$, the recurrence gives $S_{i+1}\ge J S_i>0$. Otherwise $|y(-L)^d|>J^d$. Either way $S_d\ne0$ at a zero. The square identity forces $y>0$ and $a$ even by comparing powers of two. Factoring with $v=2^{a/2}$ then [halves the degree and exponent](TagetesDescent.lean).

The [three remaining cases](TagetesLower.lean) now give contradictions.

- At $m=8$, three halvings give $P_1(v)=0$ with $v$ even, but $P_1(v)\equiv2\pmod4$.
- At $m=16$, four halvings require $16\mid w/2$. The value $w/2=16$ would give $g=17$, excluded since $e\equiv1\pmod6$ forces $p\equiv r\equiv1$ or $5\pmod6$ and $g\equiv3\pmod6$. Thus $4\mid v$ after descent, but $P_1(v)\equiv4\pmod{16}$.
- At $m=24$, three halvings give $4\mid v$ and $P_3(v)=0$. Here $J=6$ and $4\mid W$, so $P_3(v)\equiv8\pmod{16}$.

### Counting the records

For $p<2^A$ and $m\le31$, the existing small-exponent estimate applies with $s\le2A+4$. For larger $p$, choose $Z\le m$ with $m+1\le64Z^2$ and take $U\le2K$, $G\le A+K$, $K\le A$, $A\ge7$. The [witness](TagetesWitness.lean) satisfies $|z|<Z2^K$ and $0<|P_m(\tau t)|<2^{5mA}$. Each record therefore admits at most $5m$ distinct prime divisors $r\ge2^A$, each fixing $p=(r-g)/m$.

The [record count](TagetesCount.lean) stores $g$ and $u$ as odd integers along with the side, two signs and the sign of $z$. This gives the coefficient $20mZ$. For the 14 new multipliers take $Z=1$, giving $20(4+6+\cdots+30)=4760$. In the fixed-width union $K\ge3$ and $A\ge K+4$, so the [shorter bound](TagetesShort.lean) $|z|<3\cdot2^{K-3}$ applies. It reduces 4760 to 1785. Adding 1819 from the earlier families gives 3604.

The arithmetic check covered 91,270 synthetic congruences and all four sign pairs. Of these, 28 met the size restrictions and two also met the shorter bound's hypotheses. A separate calculation tested 154,800 lower-side records, including 640 ties between the powers of two in the outer terms. It checked the numerical bounds through 5,000. These tests do not establish an exceptional pair or a frequency among candidates. The general height and cost bounds and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 19 new modules and 65 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `SolidagoDensity` import with original upstream objects. It rechecked all 280 constants, including 262 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 65 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `SolidagoDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
