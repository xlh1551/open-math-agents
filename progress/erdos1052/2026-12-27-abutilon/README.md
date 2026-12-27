# Erdős 1052 · Prime cofactors below a multiple of $p-1$

For primes $p,r$ with $r=3p-8$, [**abt_five_point**](AbutilonComplete.lean) proves the restricted height bound **$4h+s\le e+15$** in the ranges below. Set $a=\lfloor\log_2 r\rfloor$.

| Side | Sufficient condition | Width covered when $a\ge617$ |
|---|---|---|
| Lower, $2j\le e$ | $3\lfloor(u+1)/2\rfloor+31\le a$ | $u\le390$ |
| Upper, $e<2j$ | $3u+31\le a$ or both $u\ge15$ and $3u\le a+4$ | $u\le208$ |

[**abt_at_617**](AbutilonComplete.lean) verifies the last column with no exceptional classes. Since $e$ is odd here, the largest possible widths in those intervals are 389 and 207.

## Scope and notation

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n)=pr,\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The theorem concerns these data only. It does not settle Erdős 1052 or give an unrestricted cost bound.

## General result

[**abt_point**](AbutilonHeight.lean) extends the [offset-one argument](../2026-12-27-zygophyllum/README.md) to every positive odd $t$ in $r+t=m(p-1)$ for odd $m\ge3$. Let $t+1=2k$ and set

$$
D=2^k,\quad M=2^t,\quad G=2^{2k-2},\quad B=2^u,\quad H=2^{\lfloor(u+1)/2\rfloor}.
$$

Take $C=1$ below and $C=B$ above. Write $X=\max(C,H)$. One may always use $c=0$. Above, one may also take $c=2k+2+v$ if $v\ge0$, $2^v\mid m+t$ and $u\ge2k+3+2v$.

Either of the following [tests](AbutilonRadius.lean) gives $4h+s\le e+15$.

1. Choose a natural $Z$ with $m\le8Z^2$ and put $R=\max(mD^2,mD+(m+t)GZ)X$. Require
   $$(D^2+2D\cdot2^m+1)R^m<r(2^c)^m.$$
2. Above, when $m\le2k$ and $u\ge2k+1$, it suffices that
   $$D^2(mD^2 B)^m<r(2^c)^m.$$

[**abt_room**](AbutilonRoom.lean) derives $m<r$ and $2H\le p$ from either test. Neither is an additional hypothesis.

For the table take $m=3$, $t=5$, $D=8$ and $Z=1$. Then $R=192X$ and $193\cdot192^3<2^{31}$. For $u\ge15$ above, choose $v=3$ and $c=11$. The second test uses $64\cdot192^3<2^{29}$ and gains 33 bits on the right. This yields $3u\le a+4$ in [**abt_five**](AbutilonLog.lean).

## Why the integer cannot vanish

On failure, put $x=2^{\lfloor e/2\rfloor}$. The [quotient witness](AbutilonWitness.lean) gives

$$
16q^2<Bpr,\quad q\equiv1+B\pmod8,\quad q+2Hx\equiv1+B+2Cx^2\pmod e,
$$

with $q\ge2B$ above. The [power relations](AbutilonPowers.lean) are $Dx\equiv1\pmod p$ and $x^m\equiv D\pmod r$. Thus $Mq+DH=M(1+B)+C+pz$ for some integer $z$. Set

$$
J=mD^2C,\quad W=mD^2H,\quad L=m(C-DH)+(m+t)z.
$$

Then $Jx^2\equiv Wx+L\pmod r$. With $S_0=2$, $S_1=W$, $S_{i+2}=WS_{i+1}+JL S_i$, [eliminating $x$](AbutilonEliminate.lean) gives
$$
r\mid Y,\qquad Y=D^2J^m-D S_m+(-L)^m.
$$

The distinction between large and small $m$ matters. Even with $J\ne0$, arbitrary triples can have $Y=0$ when $m\le2k$. The [nonvanishing proof](AbutilonPositive.lean) uses the following split.

* For $m>2k$, a zero forces $L$ and $W$ even. Then $2^{\lfloor(i+1)/2\rfloor}\mid S_i$, forcing $J$ even too. [Descent](AbutilonDescent.lean) divides all three coefficients by two and uses homogeneity to contradict minimality of $|J|$.
* For $m\le2k$, a zero forces $M\mid L$ since $M$ divides both $J$ and $W$. The [identity](AbutilonForce.lean) $pL=r(C-DH)+(m+t)M(q-1-B)$ gives $DH\equiv C\pmod M$. This forces $C=B$ and $u\ge t$. The [upper estimates](AbutilonEstimate.lean) give $W+|L|\le J$. Consequently $|S_i|\le2J^i$ and $D\ge4$ implies [strict positivity](AbutilonDominance.lean). If $u\ge2k+1$, then $L\ge0$ and odd $m$ gives $Y\le D^2J^m$.

For the first test the [coefficient bounds](AbutilonMagnitude.lean) give $|z|\le GZH$ and $|J|,|W|,|L|\le R$. Thus $|Y|\le(D^2+2D\cdot2^m+1)R^m$. For either test the [power of two](AbutilonEven.lean) divides all three coefficients, so [homogeneity](AbutilonNorm.lean) gives $(2^c)^m\mid Y$. Since $r$ is odd and $Y\ne0$, the lower bound $r(2^c)^m\le|Y|$ contradicts the chosen test.

## Independent checks

The arithmetic checker tests 30,618 descent and scaling cases. It finds 42 zeros with $J\ne0$ outside the descent range. It also checks 73,376 synthetic records for 2,293 prime pairs, 2,240 implications for the side, 25,578 positivity estimates and 24,360 sharper bounds. The example $p=1+12\cdot756172\cdot3^{374}$, $r=3p-8$ uses the primality checks in [Xanthorhiza](../2026-12-27-xanthorhiza/check.py). These examples verify arithmetic conditions only. No existence of admissible data is claimed.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 16 new modules and 42 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ZygophyllumComplete` import with original upstream objects. It rechecked all 156 constants, including 152 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 42 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ZygophyllumComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
