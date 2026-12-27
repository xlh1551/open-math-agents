# Erdős 1052 · Direct height bounds from signed differences

For the restricted data below, let $e=pr$ with $p$ prime. [**zyg_examples**](ZygadenusComplete.lean) proves **$4h+s\le e+15$ without exceptional classes** in the following ranges. The cofactor $r$ may be composite. Neither row needs a further lower bound on $p$.

| Cofactor $r$ | Condition | Lower side $2j\le e$ | Upper side $e<2j$ |
|---|---|---|---|
| $3p-4$ | $p\equiv5\pmod8$ | $u\le20$ | $u\le24$ |
| $41p-4$ | $p\equiv1\pmod4$ | $u\le20$ | $u\le20$ |

These are opposite signs of offset from a multiple of $p-1$. The first cofactor is $3(p-1)-1$. The second is $41(p-1)+37$, beyond the positive offset limit of 35 in the [earlier direct test](../2026-12-27-yellowbells/README.md).

## Assumptions

Use **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad
u=|e-2j|,\quad U=2^u .
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A failure means that all the restricted hypotheses hold but $4h+s>e+15$.

## A pointwise test for either sign

[**zyg_point**](ZygadenusWindow.lean) applies to $r=mL+t$ or $r+t=mL$ with $m,t$ nonnegative. Use $L=p-1$, or an even $L$ with $p=2DL+1$ for odd $D$ and $2^L\equiv1\pmod p$. There is no fixed cutoff on $t$. The inequalities below determine whether a given offset is covered.

Take $g=1$. One may instead choose $g=15$ when $e=2N+t$ in the positive case or $e+t=2N$ in the negative case, with $4\mid N$ and $2^N\equiv1\pmod p$. This [alignment condition](ZygadenusPhase.lean) holds in both examples. Indeed $N=(p-1)(r+m)/2$ is a multiple of both $p-1$ and 4 since $r,m$ are odd and $p\equiv1\pmod4$.

Use the row matching the sign and side. Put $i=\max(t-u,0)$, $k=\max(u-t,0)$ and $F_0=2^{\lfloor t/2\rfloor+\lfloor(u+3)/2\rfloor}$.

| Offset | Side | $H$ | $V$ | $F$ | $Q$ |
|---|---|---|---|---|---|
| Positive | Lower | $1$ | $2^t$ | $F_0$ | $2^{42}$ |
| Positive | Upper | $1$ | $2^{t+u}$ | $F_0$ | $2^{36}U$ |
| Negative | Lower | $2^t$ | $1$ | $F_0$ | $2^{42}$ |
| Negative | Upper | $2^i$ | $2^k$ | $2^{\lfloor(i+k)/2\rfloor+1}$ | $2^{36}U$ |

For each of $(A,B)=(F,V)$ and $(A,B)=(0,V+F)$ compute

$$
\beta(A,B)=g\left(1+\left(gp\big(A+8-(B\bmod8)\big)+7\right)\bmod8\right).
$$

The [test](ZygadenusTest.lean) requires these two inequalities for **each** pair.

$$
U H^2 r\le4096\beta(A,B)^2p,\qquad
H(1+U)+B\le HQ+A+p\beta(B,A).
$$

The second inequality follows immediately when $H(1+U)+V+F\le HQ$. The first inequality still has to be checked.

## Why the test works

At a failure $p$ is odd. Thus $(gp)^2\equiv1\pmod8$, and [**zyg_attain** and **zyg_least**](ZygadenusResidue.lean) identify $\beta(A,B)$ as the smallest positive multiple $c$ of $g$ satisfying $pc+B\equiv A\pmod8$. The formula takes the value $8g$ for the zero residue of $c/g$.

The [positive](ZygadenusPositive.lean) and [negative](ZygadenusNegative.lean) constructions give an integer quotient $q$ with $Q<q<2^\ell$, $q\equiv1+U\pmod8$ and $2\ell+4h=e+u+4$. For one of the two pairs,

$$
x=Hq+A,\qquad y=H(1+U)+B,\qquad x\equiv y\pmod{gp},\quad x\ne y,\quad x\le y+Hq.
$$

For positive offsets the [second test at $(0,V+F)$](ZygadenusCap.lean) implies $2^t\le2^{42}+120p$, because $\beta\le120$. This supplies the size hypothesis in the [exclusion of equality for large offsets](ZygadenusData.lean). The earlier low-bit obstruction handles short offsets below.

The [comparison proof](ZygadenusBound.lean) now considers both orders.

* If $y>x$, the modular lower bound gives $y\ge x+p\beta(B,A)>HQ+A+p\beta(B,A)$, contradicting the second inequality.
* If $x>y$, then $p\beta(A,B)\le x-y\le Hq<H2^\ell$. Failure gives $12+2\ell\le s+u$. Squaring and using $2^s\le pr$ yields $4096\beta(A,B)^2p<U H^2r$, contradicting the first inequality.

## The two applications

For [**$3p-4$**](ZygadenusThree.lean) the alignment allows $g=15$. Here $15p\equiv3\pmod8$. At a failure $u$ is odd. When $u\ge3$ the two choices of pair both give $\beta(A,B)=75$ below and $120$ above. Since $r<3p$, the first tests follow from

$$
3\cdot 4\cdot 2^{20}\le4096\cdot75^2,\qquad
3\cdot 2^{24}\le4096\cdot120^2.
$$

For $u=1$ the general lower bound $\beta\ge15$ suffices. The simpler comparison with $HQ$ proves the second test on each side.

For [**$41p-4$**](ZygadenusForty.lean) both $F$ and $V$ vanish modulo 8, giving $\beta=120$ in both orders. The first test uses $41\cdot2^{20}\le4096\cdot120^2$. On the lower side $1+U+V+F\le2^{42}$. On the upper side a putative failure implies $u+88\le s\le2\lfloor\log_2 p\rfloor+7$. For $u\le20$ this gives $p\ge2^{u+31}$, enough for $1+U+V+F\le120p$. This is why no separate lower bound on $p$ appears in the theorem.

## Independent checks

The [checker](check.py) verifies 4,096 minimum calculations, 32,064 synthetic nonzero differences in 16 combinations and 84 branches of the examples. It finds 9,872 cases with $y>x$. The synthetic values test congruences and comparisons without assuming the full forest conditions.

Two large prime pairs illustrate the cofactor formulas. They do not show that admissible data exist.

| $r$ | $p$ | Bits of $p$ | Bits of $r$ | $s$ |
|---|---|---|---|---|
| $3p-4$ | $1+4\cdot2108119\cdot7^{215}$ | 627 | 629 | 1254 |
| $41p-4$ | $1+36\cdot2434950\cdot3^{373}$ | 618 | 623 | 1240 |

For the scalar prime certificates a known prime power exceeding the square root of the candidate divides the order of a witness modulo each prime divisor. In the first row the checker also certifies $z=(r-1)/2$ with a determinant-one matrix of trace 4. Its order modulo any prime $v\mid z$ is divisible by $7^{215}$ and divides $v(v^2-1)$. Since $v\ne7$, one of $v-1,v+1$ is divisible by $7^{215}$. Thus $v\ge7^{215}-1>\sqrt z$.

General composite exponents and the unrestricted cost bound remain open. The direct criterion does not settle Erdős 1052.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 12 new modules and 32 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `YellowbellsComplete` import with original upstream objects. It rechecked all 114 constants, including 109 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 32 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `YellowbellsComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
