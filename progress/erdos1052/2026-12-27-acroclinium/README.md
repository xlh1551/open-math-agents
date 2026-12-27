# Erdős 1052 · Prime cofactors above a multiple of $p-1$

Let $e=pr$ with $p,r$ prime. [**acr_point**](AcrocliniumHeight.lean) gives the restricted bound **$4h+s\le e+15$** under an explicit size test for $r=m(p-1)+t$, where $m\ge3$ and $t\ge1$ are odd. It includes $t=1$ and allows either order of $m$ and $t$.

## Which widths are covered?

Write $a=\lfloor\log_2 r\rfloor$. [**acr_widths**](AcrocliniumComplete.lean) proves the first two rows. The last two show how the earlier results for negative offsets fit alongside them. All four rows use the same restricted data and require no exceptional classes or additional congruence on $p$.

| Prime cofactor $r$ | Offset from $m(p-1)$ | Lower bound on $a$ | Below, $2j\le e$ | Above, $e<2j$ | Lean theorem |
|---|---|---|---|---|---|
| $3p-2$ | $+1$ | 619 | $u\le404$ | $u\le206$ | [acr_widths](AcrocliniumComplete.lean) |
| $5p-2$ | $+3$ | 628 | $u\le240$ | $u\le122$ | [acr_widths](AcrocliniumComplete.lean) |
| $3p-4$ | $-1$ | 628 | $u\le408$ | $u\le210$ | [zph_at_628](../2026-12-27-zygophyllum/ZygophyllumComplete.lean) |
| $3p-8$ | $-5$ | 617 | $u\le390$ | $u\le208$ | [abt_at_617](../2026-12-27-abutilon/AbutilonComplete.lean) |

Use **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Set

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|,\quad w=\lfloor(u+1)/2\rfloor.
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Here $e$ and $u$ are odd, so the last possible width in each displayed range is one less than its even cap.

The [variable bounds](AcrocliniumComplete.lean) hold whenever any applicable entry in a row is satisfied.

| $r$ | Below | Either side | Above, $u\ge7$ |
|---|---|---|---|
| $3p-2$ | $3w+11\le a$ | $3u+11\le a$ | $3u+2\le a$ |
| $5p-2$ | $5w+25\le a$ | $5u+30\le a$ | $5u+15\le a$ |

## The general test

For $t=2k+1$ choose a natural $Z$ satisfying $m+1\le8Z^2$. Put $D=2^k$, $B=2^u$, $H=2^w$, and take $C=1$ below or $C=B$ above. Define

$$
\delta=|m-t|/2,\qquad R=m\max(CD^2,HD)+\delta ZH,\qquad F=1+2D\cdot2^m+D^2.
$$

Take $c=0$ on either side. Above, one may instead take $c=v+2$ if $v\ge0$, $2^v\mid |m-t|$ and $2c+1\le u$. The [sufficient test](AcrocliniumRadius.lean) is

$$
F R^m < r(2^c)^m.
$$

It implies $m<r$, $2D^2H\le p$ and $r\le(m+1)p$ by [**acr_room**](AcrocliniumRoom.lean). In the first two rows of the table, [**acr_three** and **acr_five**](AcrocliniumExamples.lean) take $Z=1$ and use $c=3$ above when $u\ge7$. For $m=3$ one has $18\cdot4^3<2^{11}$. For $m=5$ the bounds are $133\cdot11^5<2^{25}$ below and $133\cdot21^5<2^{30}$ on either side.

## The obstruction at offset one

A failure yields a [quotient](AcrocliniumWitness.lean) $q$ with $16q^2<Bpr$, $q\equiv1+B\pmod8$, and $q\ge4B$ above. For $x=2^{\lfloor e/2\rfloor}$,
$$
q+2Hx\equiv 1+B+2Cx^2\pmod e,\qquad x\equiv D\pmod p,\qquad Dx^m\equiv1\pmod r.
$$

The [first prime](AcrocliniumPowers.lean) and parity give an integer $z$ with $q+2HD=1+B+2CD^2+2pz$. Define

$$
J=mC,\quad W=mH,\quad L=m(CD^2-HD)+(m-t)z.
$$

Then $Jx^2\equiv Wx+L\pmod r$. For $S_0=2$, $S_1=W$, $S_{i+2}=WS_{i+1}+JL S_i$, [elimination](AcrocliniumEliminate.lean) gives

$$
r\mid Y,\qquad Y=J^m-D S_m+D^2(-L)^m.
$$

At $t=1$ we have $D=1$. Substituting $L_0=J-W$ makes $Y$ vanish identically, since then $S_i=J^i+(W-J)^i$. Two facts exclude a zero at the actual coefficient.

* Below, $q\equiv1+B\pmod8$ and $H$ even rule out $z=0$ modulo 4. Thus $L-L_0=(m-1)z\ne0$. The [divided difference](AcrocliniumDifference.lean) of $S_m$ is even, whereas that of $(-L)^m$ is odd. Their difference cannot vanish.
* Above, $q\ge4B$ gives $z>0$, so $L>L_0\ge0$. The [recurrence comparison](AcrocliniumOne.lean) shows $S_m$ cannot decrease, while $(-L)^m$ strictly decreases. Hence $Y<0$.

For $t\ge3$, below the term $J^m$ is odd and $D$ is even. Above, the [signed bounds](AcrocliniumMagnitude.lean) give $-H\le2z\le mH$ and $t\le D^2$. These imply [**$L\ge J>0$**](AcrocliniumUpper.lean), again making $Y<0$. This proves [nonvanishing](AcrocliniumNonzero.lean) in every case.

The [coefficients](AcrocliniumCoeff.lean) have absolute values at most $R$ and are [divisible by $2^c$](AcrocliniumEven.lean). Homogeneity and the [growth bound](AcrocliniumBase.lean) now give $r(2^c)^m\le|Y|\le F R^m$, contradicting the test.

## Arithmetic examples

The checker tests 19,600 lower divided differences, 14,560 upper comparisons, 84,480 synthetic records across 2,640 prime pairs and 25,920 coefficient bounds. It also checks primality and widths for

* $p=1+12\cdot2517907\cdot3^{374}$ with $r=3p-2$,
* $p=1+4\cdot2146864\cdot7^{215}$ with $r=5p-2$.

For each certificate a prime power greater than the square root of the candidate divides the order of a witness modulo every prime divisor. In the second example the checker certifies $(r-1)/2$ first. The examples show that the arithmetic hypotheses can hold. They do not exhibit admissible data. The unrestricted height and cost bounds and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 17 new modules and 42 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `AbutilonComplete` import with original upstream objects. It rechecked all 140 constants, including 136 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 42 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `AbutilonComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
