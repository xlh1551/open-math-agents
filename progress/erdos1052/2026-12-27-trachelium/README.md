# Erdős 1052 · Uniform residue bounds for every admissible multiplier

There is a single set of at most $2^{231}$ excluded residue classes modulo $2^{256}$ in the restricted case below. Write $e=pr$ for primes $p,r$ and $r=mp+g$ with $m,g\ge1$. Set $w=m+g-1$. By [**tcl_at_256**](TracheliumAll.lean), outside these classes

$$
4h+s\le e+15
$$

whenever $u\le256$ and either $u+w\le768$ or both $2j\le e$ and $w\le768$. This removes the separate $m\le31$ limit from the [Tagetes residue test](../2026-12-27-tagetes/README.md). The same set works for every permitted $m$, including cases where more than one choice is possible.

For example, $m=512$ allows $g\le257$ on the lower side and $g\le257-u$ on the upper side. The excluded classes occupy at most one in $2^{24}$ odd classes. Nothing here establishes a distribution for the exponents of actual candidates. The [Tithonia bound](../2026-12-27-tithonia/README.md) of $2^{170}$ counts distinct exponents and uses the smaller offset limit 512.

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is exceptional if some $n,S$ under these hypotheses give $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

## Two windows at arbitrary precision

For every $R\ge4$, [TracheliumDensity](TracheliumDensity.lean) gives one set $E\subseteq[0,2^R)$ of size at most $2^{31+f}$ for each row. Round down except where a ceiling is shown.

| Theorem | $T$ | $U$ | $V$ | $k$ | $G$ | $K_0$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **tcl_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $3R$ | $\lceil7R/10\rceil$ | $\lceil7R/9\rceil$ |
| **tcl_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $93R/25$ | $\lceil9R/10\rceil$ | $\lceil44R/45\rceil$ |

The [height theorem](TracheliumHeight.lean) applies when $e\bmod 2^R\notin E$ and any of these conditions hold.

- $s\le T$ and $u\le U$.
- $e$ is prime and $e-2j\le\max(V,s+k)$.
- $e=pr$ for primes $p\le r$, $u\le U$, and either $u+r-p\le G$ or both $2j\le e$ and $r-p\le G$.
- $e=pr$ for primes $p,r$ with $r>2p$, $u\le U$, and either $u+r-2p\le G$ or both $2j\le e$ and $r-2p\le G$.
- $e=pr$ for primes $p<r<2p$, $u\le U$ and $u+2(2p-r)\le2K_0+1$.
- $e=pr$ for primes $p,r$ with $r=mp+g$, $m,g\ge1$, $u\le U$, and either $u+w\le G$ or both $2j\le e$ and $w\le G$.

[**tcl_extends** and **tcl_all_range**](TracheliumJoint.lean) give the inclusions. The [rate bounds](TracheliumAll.lean) give $2^b |E|\le2^{R-1}$ for $9(b+32)\le2R$ in the first row and $45(b+32)\le R$ in the second. When $31+f\ge R$, the cardinality bound permits the whole range. The proof uses this case for $4\le R<144$ and $4\le R<1440$, respectively.

## Why a zero can still be counted

The [witness](TracheliumWitness.lean) for $m\ge3$ usually gives a nonzero multiple of $r$ by a recurrence. The previous argument ruled out zeros for even $m\le512$. Here $m$ grows with $R$. A zero may defeat the prime-divisor count, but the signed quotient equation then determines a residue.

Let $A,K$ be the thresholds below, $N=A+K$, $H=2^{(u+1)/2}$ and $B=2^u$. We only need to handle $p\ge2^A$, with $A\ge2R$ and $N\le4R$. The upper side and odd multipliers already give a nonzero multiple. At a lower-side zero for even $m$, the [signed comparison](../2026-12-27-tithonia/TithoniaSigned.lean) forces $H=2^{w/2}$. Consequently $g=u+2-m$. Set $z=\pm 2^{(u+1)/(2m)}$, where the exponent is integral by the [quadratic obstruction](../2026-12-27-tithonia/TithoniaScale.lean). [Eliminating the signed index](TracheliumZero.lean) from the quotient equation gives

$$
z^2 g(q-1-B)=2mp(zH-1).
$$

Store only $m,u$, the sign of $z$ and the word $(d-1)\bmod 2^{2R}$. In this case $j\ge2R$, so the lower equation gives

$$
d q\equiv 1+B d^2\pmod{2^{2R}}.
$$

Because $d$ is odd, the word determines $q\bmod 2^{2R}$. The factor $zH-1$ is odd and $0<2m\le8R\le2^R$. [Cancellation](TracheliumCancel.lean) therefore leaves at least $R$ bits of $p$. Thus [each record](TracheliumFiber.lean) gives at most one class $p(mp+g)\bmod 2^R$. Using the [word bound](TracheliumWords.lean), this branch costs at most

$$
2(N+1)(U+1)\cdot776057\cdot 2^{\lceil10R/18\rceil}.
$$

This argument allows zeros without asserting that any occur.

## Counting the nonzero cases

For $L=\lceil U/2\rceil$ set $Y=(N+1)2^L$. Let $\delta$ equal zero on the lower side and one on the upper side. Define $v=N-w-\delta u$. The window ensures $0\le v\le N$. The [index bound](TracheliumSlack.lean) uses the exact identity $2^{\delta u}(2^{w/2})^2=2^{N-v}$ to bound the absolute signed index by a strict upper limit $Y+2^{\max(K-v,0)}$.

For fixed $m,v$ store one of $L$ odd widths, four bits for the side and signs, and the absolute index. The [reconstruction](TracheliumFinish.lean) gives a positive multiple of $r$ below $2^{5mA}$. At most $5m$ distinct prime divisors can reach $2^A$, and each fixes $p=(r-g)/m$. Summing over $v$ and $m$ yields the [bound](TracheliumCount.lean)

$$
40(N+1)^2(U+1)\big((N+1)Y+2^{K+1}+N+1\big).
$$

## Combining the bounds

In the nontrivial range set $t=\lfloor(R-144)/80\rfloor$. Take $A_0=\lfloor23R/10\rfloor$ or $\lfloor141R/50\rfloor$ in the respective windows. Use $A=A_0-5-t$ and $K=K_0+5+t$, preserving $N=A_0+K_0$. Since $N+1\le 2^{11+2t}$, the case $p<2^A$ gives $s\le2A+11+2t-1\le T$.

The [window inequalities](TracheliumWindows.lean) and [cardinality estimates](TracheliumBudget.lean) bound the zero cases by $2^{26+f}$ and the nonzero cases by $2^{28+f}$. For the former estimate one may even replace $2(N+1)$ by $4(N+1)^3$. The [union](TracheliumJoint.lean) with the earlier families fits because

$$
2^{30}+2^{22}+2^{13}+2^{20}+2^{22}+2^{20}+2^{26}+2^{28}<2^{31}.
$$

The arithmetic checks include 14,700 identities, 64,128 reduced records with both signs, 6,096 residue reconstructions, 524,280 cancellation tests and both sets of numerical inequalities for $4\le R\le10{,}000$. These finite checks use synthetic inputs. The general height and cost inequalities and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 14 new modules and 37 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `TithoniaAll` import with original upstream objects. It rechecked all 220 constants, including 198 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 37 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `TithoniaAll` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
