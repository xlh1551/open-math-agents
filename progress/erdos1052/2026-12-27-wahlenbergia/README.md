# Erdős 1052 · Cofactors near multiples of an even period

Let $e=pr$ with $p$ prime. Under the restricted hypotheses below, [**whg_examples**](WahlenbergiaComplete.lean) proves that **one set of at most $2^{231}$ classes modulo $2^{256}$** works for all three rows. If $e$ lies outside that set, then $4h+s\le e+15$.

| Cofactor $r$ | Hypothesis on $p$ | Width difference |
|---|---|---|
| $5(p-1)/2+7$ | $p\equiv1\pmod 8$ | $u\le205$ |
| $7(p-1)/2-5$ | $p\equiv1\pmod 8$ | $u\le195$ |
| $19L+7$ | $p=6L+1$, $L$ even, $2^L\equiv1\pmod p$ | $u\le191$ |

For the first row, [**whg_data_five**](WahlenbergiaPositive.lean) proves the same inequality **without any exceptional classes** when $p\ge2^{22}$ and $u\le15$. The cofactor $r$ may be composite in all three rows.

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad
u=|e-2j|,\quad a=\lfloor\log_2 p\rfloor.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The lower side means $2j\le e$. A failure is a pair $(e,d)$ for which the hypotheses hold and $4h+s>e+15$.

[Vallisneria](../2026-12-27-vallisneria/README.md) treats offsets from multiples of $p-1$. Here the step can be a shorter even period $L$ of 2 modulo $p$. In [**WhgPeriod**](WahlenbergiaPeriod.lean) we require

$$
D\text{ odd},\qquad L\text{ even},\qquad p=2DL+1,\qquad 2^L\equiv1\pmod p .
$$

Any such $L$ works. When $p\equiv1\pmod8$, **whg_half** supplies the case $D=1$, $L=(p-1)/2$.

## The full range at 256 bits

[**whg_at_256**](WahlenbergiaComplete.lean) allows all positive integers $b$ and nonnegative $m,t$ with $m,D,t<2^{b+1}$. The same set works for both alternatives in [**WhgWindow**](WahlenbergiaWindow.lean).

* For $r=mL+t$ with $t\ge7$, require $u+7b\le219$ and $2t+7b\le1378$. If $2j>e$, also require $2(t+u)+7b\le1378$.
* For $r+t=mL$ with $r,t\ge1$, require $u+2t+7b\le219$.

The rows of the table use $b=2,2,4$ respectively. At the stated width limits the first two rows have $205+14=219$ and $195+10+14=219$. The last has $191+28=219$. The exception bound is a proportion of at most $2^{-25}$ among residue classes. It gives no distribution law for the actual exponents.

## A joint estimate at arbitrary precision

For every $R\ge4$, each row below gives a set $E$ modulo $2^R$ with $|E|\le2^{31+f}$. The [uniform bounds](WahlenbergiaDensity.lean) retain the entire Vallisneria conclusion for that row and add the new cases outside $E$.

| Window | $B$ | $f$ | Sufficient for $2^c\lvert E\rvert\le2^{R-1}$ |
|---|---|---|---|
| Standard | $\lfloor2R/5\rfloor$ | $\lceil7R/9\rceil$ | $9(c+32)\le2R$ |
| Wide | $\lfloor3R/5\rfloor$ | $\lceil44R/45\rceil$ | $45(c+32)\le R$ |

The [rate theorems](WahlenbergiaRates.lean) hold for nonnegative integers $c$. If $31+f\ge R$, the bound allows all classes.

Choose $b\ge1$, $K\ge0$ with $3b+1+K=B$ and $m,D,t<2^{b+1}$. Under the period hypothesis take one of these [two branches](WahlenbergiaFamily.lean).

* **Positive offset**. Let $r=mL+t$, $t\ge7$, $W=u$ and $\max(u,t)\le a+K$. When $2j>e$, also require $u+t\le a+K$.
* **Negative offset**. Let $r+t=mL$, $t,r\ge1$, $W=u+2t$ and $u+t\le a+K$.

The [height estimate](WahlenbergiaHeight.lean) outside $E$ is

$$
4h+\min(s+W,2a+2K+19)\le e+W+15.
$$

Since $s\le2a+b+2$, [**whg_full**](WahlenbergiaWindow.lean) gives $4h+s\le e+15$ when $W+7b\le2B+15$. At $R=256$ the standard choice gives $B=102$. For $s\le1177$ the previous range already covers $u\le256$. Otherwise $1178\le2a+b+2$ implies $2(a+K)\ge1378-7b$. This yields the explicit bounds above.

For the positive offset [**whg_data**](WahlenbergiaPositive.lean) proves the minimum estimate directly at $K=0$ under the period and positive branch conditions alone. No restriction involving $b$ or exceptional set is needed.

## Why the shorter period works

Set $2N=L(2Dr+m)$. The [period calculation](WahlenbergiaPeriod.lean) gives $e+mL=2N+r$. Thus $e=2N+t$ in the positive case and $e+t=2N$ in the negative case. Since $2^{2N}\equiv1\pmod p$, the prime field gives $2^N\equiv\pm1\pmod p$. The [sign argument](WahlenbergiaPhase.lean) now uses the same equations as for the longer period.

Suppose the new estimate fails and $e\ge64R$. The earlier quotient bounds and exclusions give two distinct integers whose absolute difference is $pc$ with $0<c<2^{K+3}$. For the [positive offset](WahlenbergiaPositive.lean) the congruence holds modulo $8p$, so $K=0$ is impossible. For the [negative offset](WahlenbergiaNegative.lean) the congruence used here is modulo $p$, which supplies no such general exclusion. The previous exceptional set already contains the residues for $e<64R$.

### Two possible exponent residues

Put $M=2^R$, $z=p\bmod M$ and $y=e\bmod M$. The [reconstruction](WahlenbergiaWord.lean) bounds the possible $z$ using the same quotient as before. The denominator $2D$ introduces a new step. The [lift calculation](WahlenbergiaLift.lean) gives

$$
D(2y)\equiv z\big(m(z-1)+2Dt'\big)\pmod M,
$$

where $t'=t$ for a positive offset and $t'=M-(t\bmod M)$ for a negative one. The latter choice avoids truncated subtraction.

For fixed $z$ and parameters, any two solutions have the same $2y\bmod M$ since $D$ is odd. The other part of the division, $\lfloor 2y/M\rfloor$, is 0 or 1 for $0\le y<M$. These two values distinguish all the solutions, giving at most two possible residues for $e$.

### Counting both signs

At a failure $t$ is odd, and $D$ is odd by hypothesis. The [code](WahlenbergiaCodes.lean) stores $\lfloor D/2\rfloor$ and $\lfloor t/2\rfloor$ using $b$ bits each and $m$ using $b+1$ bits. For fixed $m,D,t$, width, side, sign, orientation and earlier word, the count includes at most $2^{K+2}$ prime residues and two lifts per residue. The total exponent from these factors is

$$
(b+1)+b+b+(K+2)+1=B+3.
$$

There are at most $(B+1)/3$ eligible choices of $b$ per offset sign. The [combined count](WahlenbergiaCount.lean) for the two new families is at most $\tfrac23\,2^{28+f}$. The [joint bound](WahlenbergiaJoint.lean) uses the earlier count before rounding it up. Its coefficient of $2^f$ is $H=1{,}956{,}651{,}009$, and $3(2^{31}-H)-2\cdot2^{28}=35{,}627{,}005>0$.

## Independent arithmetic examples

The [checker](check.py) tests 131,040 inputs for the two-lift bound, 15,671 nonzero reconstructions across all 16 sign, side and orientation combinations, and 16,336 endpoints of the 256-bit range. The 1,318 synthetic equalities lack the forest conditions used in the proof.

For three large examples set $X=3^{374}$, $L=12AX$, $p=1+2DL$ and $r=1+6z$. Use $z=2mAX+1$ for $+7$ and $z=2mAX-1$ for $-5$.

| $A$ | $D$ | $m$ | Offset | $s$ | Test width |
|---|---|---|---|---|---|
| 2447148 | 1 | 5 | $+7$ | 1238 | 205 |
| 3454588 | 1 | 7 | $-5$ | 1239 | 195 |
| 2444266 | 3 | 19 | $+7$ | 1241 | 189 |

The script checks the period directly. For each pair the distances from $r$ to the nearest multiple of $p-1$ and from $p$ to the nearest multiple of $r-1$ are both at least $2^{51}$. This exceeds the earlier standard offset range at $R=256$. The examples compare arithmetic hypotheses only. They establish neither the existence of admissible data nor avoidance of the exceptional set.

The prime certificates use a known prime power $F=\ell^k\mid N-1$ with $F>\sqrt N$. The two witness tests force the order modulo each prime divisor of $N$ to be divisible by $F$. For $z$ in the second row, a determinant-one matrix satisfies $M^{z+1}=I$ modulo $z$ and $\gcd(\det(M^{(z+1)/3}-I),z)=1$. Hence its order modulo each prime divisor $v$ of $z$ is divisible by $X$. This order divides $v(v^2-1)$, the size of the special linear group in dimension two. Since $v\ne3$, one of $v-1,v+1$ is divisible by $X$, forcing $v\ge X-1>\sqrt z$.

General composite exponents and large lower-side widths remain open. The restricted estimates do not resolve Erdős 1052.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 15 new modules and 34 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `VallisneriaComplete` import with original upstream objects. It rechecked all 153 constants, including 138 theorem declarations, with no omissions. These totals include generated declarations. The axiom reports cover the 34 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `VallisneriaComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
