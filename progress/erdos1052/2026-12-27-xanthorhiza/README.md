# Erdős 1052 · Upper-side offsets

In the restricted case below, let $e=pr$ with $p$ prime and $e<2j$. The cofactor $r$ can be composite. [**xrh_examples**](XanthorhizaComplete.lean) gives **one set of at most $2^{231}$ classes modulo $2^{256}$** such that $4h+s\le e+15$ whenever $e$ is outside the set and satisfies any row of this table.

| Cofactor $r$ | Extra condition on $p$ | Width difference $u=2j-e$ |
|---|---|---|
| $3p-8$ | None | $u\le209$ |
| $7(p-1)/2-5$ | $p\equiv1\pmod8$ | $u\le205$ |
| $7(p-1)/2+1$ | $p\equiv1\pmod8$ | $u\le205$ |

For **$u\le15$**, [**xrh_point_examples**](XanthorhizaPoint.lean) proves the inequality directly in all three rows. There are no exceptional classes and no further lower bound on $p$ in that range.

## Assumptions and scope

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). Thus $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad a=\lfloor\log_2 p\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1.
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. All new estimates concern the upper side $e<2j$. The proportion $2^{-25}$ bounds the fraction of all residue classes that may be exceptional. The theorem makes no distribution assumption about the exponents that actually occur.

## Which offsets are covered?

Choose nonnegative integers $b,m$ and a positive integer $t$ with $m,t<2^{b+1}$. Define $W$ according to the cofactor.

| Relation | Range | $W$ |
|---|---|---|
| $r=mL+t$ | $1\le t\le35$ | $u$ |
| $r+t=mL$ | $r,t\ge1$ | $u+2\max(t-u,0)$ |

[**xrh_at_256**](XanthorhizaComplete.lean) gives the same bound on the size of a shared exceptional set for both choices of $L$ below.

* With $L=p-1$, require $W+5b\le219$.
* With $p=2DL+1$, $D$ odd, $L$ even and $2^L\equiv1\pmod p$, require $b\ge1$, $D<2^{b+1}$ and $W+7b\le219$.

For $p\equiv1\pmod8$ the second choice allows $D=1$ and $L=(p-1)/2$. All three examples use $b=2$. The first is $r+5=3(p-1)$. In the two negative cases $W=\max(u,10-u)$, so $W=u$ once $u\ge5$. This raises the upper-side limit for the second row from 195 in [Wahlenbergia](../2026-12-27-wahlenbergia/README.md) to 205. The third row uses a positive offset of just 1.

## Uniform estimates

For each $R\ge4$, the [two uniform theorems](XanthorhizaDensity.lean) give a set $E$ modulo $2^R$ for each row below. Each satisfies $|E|\le2^{31+f}$ and retains the previous Wahlenbergia conclusion outside $E$. The last column gives sufficient conditions for the [rate bound](XanthorhizaRates.lean) $2^c\lvert E\rvert\le2^{R-1}$ for nonnegative integers $c$.

| Range | $B$ | $f$ | Sufficient condition |
|---|---|---|---|
| Standard | $\lfloor2R/5\rfloor$ | $\lceil7R/9\rceil$ | $9(c+32)\le2R$ |
| Wide | $\lfloor3R/5\rfloor$ | $\lceil44R/45\rceil$ | $45(c+32)\le R$ |

When $31+f\ge R$ the size bound allows every residue. For the uniform version use the same offset and period conditions above, replacing the two inequalities with right side 219 by a choice of $K\ge0$ satisfying $2b+1+K=B$ for $L=p-1$ or $3b+1+K=B$ for $p=2DL+1$. The [height estimate](XanthorhizaHeight.lean) outside $E$ is

$$
4h+\min(s+W,2a+2K+19)\le e+W+15.
$$

The [logarithm bound](XanthorhizaLog.lean) gives $s\le2a+b+2$. Thus [**xrh_full**](XanthorhizaWindow.lean) yields $4h+s\le e+15$ for $W+b\le2K+17$. At $R=256$ the standard choice $B=102$ gives exactly the two cutoffs above.

## Why the negative offset costs less

Suppose $4h+s>e+15$. The upper-side quotient is $q=((2^j-d)^2+2^u)/d$. The [period calculation](XanthorhizaMod.lean) gives $e+mL=2N+r$ with $2^N\equiv\pm1\pmod p$. Write $e+u+i=2N+k$. For the positive offset take $(i,k)=(0,u+t)$. For the negative offset cancel the common part of $t$ and $u$ first, giving

$$
i=\max(t-u,0),\qquad k=\max(u-t,0).
$$

Set $F=2^{(i+k)/2+1}$ and $A=2^i(1+2^u)+2^k$. The [signed congruence](XanthorhizaSign.lean) makes $2^i q-A\pm F$ divisible by $p$ for the appropriate sign. The [size bounds](XanthorhizaSize.lean) give $q>2^{u+36}$ and $F\le A\le 2^{i+u+36}-F$ since $k\le u+35$. Hence the difference is positive and at most $2^i q$. If the uniform estimate fails, this gives a multiple $pc$ with $0<c<2^{K+3}$. Only $i$ contributes to the extra power of two on $q$, giving $W=u+2i$.

If $i=0$ and $k\ge2$, the difference is also divisible by 8, which excludes $K=0$. This covers the positive offsets and the negative offsets with $u\ge t+2$. For the remaining negative offsets, [**xrh_data_negative**](XanthorhizaPoint.lean) uses the strict positivity alone and obtains the direct minimum bound with $2a+13$ in place of $2a+19$. At $t=5$ and $1\le u<7$ we have $W\le9$, enough for $s+W\le2a+13$ in both negative examples.

## Counting the exceptions

For $e\ge64R$ a failure gives $j\ge R$. The [reconstruction](XanthorhizaRebuild.lean) uses $dq\equiv d^2+2^u\pmod{2^R}$. For the negative offset it records which of $t,u$ is larger and the value $\min(|t-u|,2R)$. Clipping at $2R$ preserves the powers needed even after halving the exponent in $F$. The [residue calculation](XanthorhizaWord.lean) combines this with the low bits of $d-1$, the sign and the offset parameters. Positive offsets reuse earlier residue sets. Small exponents already belong to the earlier exceptional set.

The [sharper count](XanthorhizaBudget.lean) replaces $f$ by $f-1$ in the earlier counting bound whenever $31+f<R$. Each of the [two new families](XanthorhizaCount.lean) then costs at most $2^{27+f}$ classes. Using the sharper bound also for three earlier contributions, the [combined count](XanthorhizaJoint.lean) fits under $2^{31+f}$ with a margin of at least $56{,}614{,}911\cdot2^f$.

## Independent checks

The [arithmetic checker](check.py) tests 5,229 normalized pairs, 564,732 comparisons of exponents, 112,347 window tests, 13,237 reconstructions and 18,418 counting bounds. The three large examples take $X=3^{374}$ and $L=12AX$.

| $A$ | $p$ | $r$ | $s$ | Test width $u$ |
|---|---|---|---|---|
| 756172 | $1+L$ | $3L-5$ | 1233 | 207 |
| 3454588 | $1+2L$ | $7L-5$ | 1239 | 203 |
| 6507 | $1+2L$ | $7L+1$ | 1221 | 205 |

The checker uses prime-power and determinant-one matrix certificates as described in [Wahlenbergia](../2026-12-27-wahlenbergia/README.md#independent-arithmetic-examples). These examples test the arithmetic hypotheses only. They do not establish admissible data or avoidance of the exceptional set.

The general composite case and the corresponding lower-side improvements remain open. This is partial progress on Erdős 1052.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 17 new modules and 45 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `WahlenbergiaComplete` import with original upstream objects. It rechecked all 238 constants, including 220 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 45 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `WahlenbergiaComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
