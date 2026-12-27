# Erdős 1052 · A height bound for two prime factors

Let $e=pr$ with $p$ and $r$ prime. In the restricted setting below, [**zph_three_point**](ZygophyllumComplete.lean) proves **$4h+s\le e+15$** when $r=3p-4$ in any of the following ranges. Write $a=\lfloor\log_2 r\rfloor$.

| Side | Sufficient condition | Width covered when $a\ge628$ |
|---|---|---|
| Lower, $2j\le e$ | $3\lfloor(u+1)/2\rfloor+16\le a$ | $u\le408$ |
| Upper, $e<2j$ | $3u+16\le a$ or both $u\ge9$ and $3u\le a+2$ | $u\le210$ |

[**zph_at_628**](ZygophyllumComplete.lean) verifies the last column. The endpoint widths that can occur are 407 and 209 because $e$ is odd. The result needs no residue condition on $p$ and excludes no exceptional classes. [Zygadenus](../2026-12-27-zygadenus/README.md) also handles composite $r$ through widths 20 and 24 when $p\equiv5\pmod8$.

## Assumptions

Use **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Set

$$
e=\nu_2(n),\qquad s=\lfloor\log_2 e\rfloor,\qquad j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

## A test for every odd multiplier

[**zph_point**](ZygophyllumHeight.lean) allows any odd multiplier $m\ge3$ with $r+1=m(p-1)$. Choose a natural $Z$ satisfying $m\le8Z^2$. Put

$$
B=2^u,\quad H=2^{\lfloor(u+1)/2\rfloor},\quad C=\begin{cases}1&2j\le e,\\ B&e<2j,\end{cases}
\quad X=\max(C,H),\quad D=4mZX.
$$

Take $c=0$ on either side. Above, for $u\ge9$, one can also use $c=5$, or $c=6$ when $4\mid m+1$. The sufficient [size test](ZygophyllumRadius.lean) is

$$
(5+4\cdot2^m)D^m < r(2^c)^m.
$$

It implies $2H\le p$ internally. [**zph_log**](ZygophyllumLog.lean) gives a convenient version in terms of bit lengths. If $X\le2^v$ and $(5+4\cdot2^m)(4mZ)^m<2^A$, it suffices that $mv+A\le a+mc$. In the table $m=3$, $Z=1$ and $37\cdot12^3=63936<2^{16}$. Taking $c=6$ on the high upper side saves 18 bits.

## Why the second prime helps

Suppose the height bound fails. With $x=2^{\lfloor e/2\rfloor}$ the [witness](ZygophyllumWitness.lean) supplies a quotient $q$ satisfying

$$
16q^2<Bpr,\qquad q\equiv1+B\pmod8,\qquad q+2Hx\equiv 1+B+2Cx^2\pmod e.
$$

The [power identities](ZygophyllumPowers.lean) give $2x\equiv1\pmod p$ and $x^m\equiv2\pmod r$. The first relation gives an integer $z$ with $2q+2H=2(1+B)+C+pz$. The [quotient bound](ZygophyllumMagnitude.lean) gives $|z|\le ZH$. Define

$$
J=4mC,\quad W=4mH,\quad L=m(C-2H)+(m+1)z.
$$

Now $Jx^2\equiv Wx+L\pmod r$. Let $S_0=2$, $S_1=W$ and $S_{i+2}=WS_{i+1}+JL S_i$. For $\alpha=Jx$ and $\beta=W-\alpha$ modulo $r$, the power sum $\alpha^i+\beta^i$ equals $S_i$. Expanding $(2J^m-\alpha^m)(2J^m-\beta^m)$ gives $J^mY$ where

$$
Y=4J^m-2S_m+(-L)^m.
$$

The first factor vanishes modulo $r$ and $r\nmid J$. Thus [elimination](ZygophyllumEliminate.lean) proves $r\mid Y$.

* [Descent](ZygophyllumDescent.lean) proves $Y\ne0$ for $m\ge3$ and $J\ne0$. A zero would force $L$, then $W$, then $J$ to be even. [Homogeneity](ZygophyllumNorm.lean) would give a zero with smaller $|J|$.
* [Divisibility](ZygophyllumEven.lean) gives $2^c\mid J,W,L$. For the upper improvement, $16\mid z$ follows from the congruence modulo 8 and oddness of $p$. Homogeneity then gives $(2^c)^m\mid Y$.
* [Growth](ZygophyllumGrowth.lean) bounds each coefficient by $D$ in absolute value and $|S_m|\le2(2D)^m$. Since $r$ is odd, $r(2^c)^m\le|Y|\le(5+4\cdot2^m)D^m$, contradicting the test.

The arithmetic checker covers 98,260 descent and scaling cases, 24,690 synthetic records over 823 prime pairs and 11,270 coefficient tests. It also checks the widths for the pair $p=1+4\cdot2108119\cdot7^{215}$, $r=3p-4$ from [Zygadenus](../2026-12-27-zygadenus/check.py). These examples only illustrate the arithmetic hypotheses. They do not establish the existence of admissible data. General composite exponents, the unrestricted cost bound and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 12 new modules and 35 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ZygadenusComplete` import with original upstream objects. It rechecked all 98 constants, including 93 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 35 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ZygadenusComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
