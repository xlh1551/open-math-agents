# Erdős 1052 · Positive offsets on both sides

The restricted height estimate is $4h+s\le e+15$. For $e=pr$ with $p$ prime, [**ybl_examples**](YellowbellsApplications.lean) proves this estimate **on both sides of $2j=e$** outside a single set of at most $2^{231}$ residue classes of $e$ modulo $2^{256}$. The direct results in the last column hold with **no exceptions** under the additional conditions shown.

| Cofactor $r$ | Condition on $p$ | With the common exceptional set | [Direct estimate](YellowbellsPoint.lean) |
|---|---|---|---|
| $5(p-1)+3$ | None | $u\le209$ | $u\le23$ if $p\equiv1\pmod4$ |
| $9(p-1)+5$ | None | $u\le204$ | $u\le21$ if $p\equiv1\pmod4$ |
| $7(p-1)/2+1$ | $p\equiv1\pmod8$ | $u\le205$ | $u\le15$ |

The third direct bound improves to **$u\le20$ on both sides and $u\le24$ on the upper side** if $p\equiv1\pmod{16}$ and $2^{(p-1)/4}\equiv1\pmod p$. See [**ybl_half_point**](YellowbellsComplete.lean).

## Assumptions

Use **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). In particular, $d>1$ divides $2^e+1$, $3\nmid d$ and the forest reached from ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad a=\lfloor\log_2 p\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The lower side means $2j\le e$ and the upper side means $e<2j$. The cofactor $r$ can be composite.

## The combined 256-bit bound

Let $r=mL+t$ with $t\ge1$, $m,b\ge0$ and $m,t<2^{b+1}$. The [positive window](YellowbellsWindow.lean) allows either choice in this table.

| Step $L$ | Conditions | $\lambda$ |
|---|---|---|
| $p-1$ | No further conditions | 5 |
| $(p-1)/(2D)$ | $D$ odd, $L$ even, $p=2DL+1$, $2^L\equiv1\pmod p$, $b\ge1$, $D<2^{b+1}$ | 7 |

In both cases require

$$
u+\lambda b\le219,\qquad 2t+\lambda b\le1378.
$$

On the upper side also require $2(t+u)+\lambda b\le1378$. [**ybl_at_256**](YellowbellsApplications.lean) covers this entire range and the previous signed ranges together. The fraction of all residue classes in the exceptional set is at most $2^{-25}$. The estimate gives no distribution law for admissible exponents.

[**Xanthorhiza**](../2026-12-27-xanthorhiza/README.md) handled short positive offsets above, and the earlier estimates already handle $t\ge7$ in this window. The new proof handles $t\le6$ below. Failure forces $t$ odd, leaving $1,3,5$. The examples use $b=2,3,2$ respectively.

## The obstruction on the lower side

Suppose $4h+s>e+15$. The [lower quotient](YellowbellsLow.lean) satisfies

$$
q>2^{42},\quad d\equiv1\pmod8,\quad 2^u d^2+1\equiv dq\pmod{2^j},\quad j\ge82.
$$

Set $F=2^{(t+u)/2+1}$ and $A=1+2^u+2^t$. The period gives $e=2N+t$ and $2^N\equiv\pm1\pmod p$. Hence [one of the signed differences](YellowbellsSign.lean) $q-A\pm F$ vanishes modulo $p$. To recover a residue from this congruence we need the difference to be nonzero as an integer.

For $u\le39$ the inequality $A+F<2^{42}$ excludes equality. For $u>39$, equality would give $q\equiv1+2^t\pmod{2048}$. Substituting in the lower congruence forces $d(1+2^t)\equiv1\pmod{2048}$. The [bit restrictions](YellowbellsExclusion.lean) rule this out.

| $t$ | Required residue | Obstruction |
|---|---|---|
| 1 | $d\equiv3\pmod8$ | $d\equiv1\pmod8$ |
| 3 | $d\equiv57\pmod{128}$ | $(d-1)/8$ would end in 0111 |
| 5 | $d\equiv993\pmod{2048}$ | $(d-1)/32$ would end in 011111 |

The earlier Ivy condition on $d-1$ allows a final zero to be removed or four final ones to be removed. An odd word must end in four ones. In the last row removing four ones would leave a word ending in 01, also impossible.

## Uniform estimates

The [family proof](YellowbellsFamily.lean) now puts every new failure into the existing residue sets. No extra classes are needed. Each row of the [uniform theorems](YellowbellsDensity.lean) gives one set $E$ modulo $2^R$ for every $R\ge4$ with $|E|\le2^{31+f}$. If $31+f\ge R$, this allows all classes. The last column gives a sufficient condition for the [rate](YellowbellsRates.lean) $2^c\lvert E\rvert\le2^{R-1}$.

| Range | $B$ | $f$ | Condition for $c\ge0$ |
|---|---|---|---|
| Standard | $\lfloor2R/5\rfloor$ | $\lceil7R/9\rceil$ | $9(c+32)\le2R$ |
| Wide | $\lfloor3R/5\rfloor$ | $\lceil44R/45\rceil$ | $45(c+32)\le R$ |

Outside $E$ retain the full Xanthorhiza conclusion. For the new lower-side range choose $m,t,b,L$ as in the step table with $1\le t\le6$. Choose $K\ge0$ with $2b+1+K=B$ for $\lambda=5$ or $3b+1+K=B$ for $\lambda=7$. When $\max(u,t)\le a+K$, the [additional estimate](YellowbellsHeight.lean) is

$$
4h+\min(s+u,2a+2K+19)\le e+u+15.
$$

Since $s\le2a+b+2$, it suffices that $u+\lambda b\le2B+15$ for the full bound. At $R=256$ the standard choice has $B=102$. If $s\le1177$, an earlier estimate already covers $u\le256$. Otherwise $1178\le2a+b+2$, and the stated 256-bit width bound implies the required caps for $t\le6$.

## Direct bounds without exceptional classes

For $r=mL+t$, $1\le t\le35$, use either step $L$ above without any size restrictions involving $b$. Assume $e<2j$ or $u\le39$. The [quotient proof](YellowbellsQuotient.lean) gives a positive integer $c$ at a failure with

$$
4096c^2p<2^u r.
$$

Indeed the signed difference equals $pc$ and satisfies $pc\le q<2^\ell$ with $2\ell+4h=e+u+4$. Failure implies $2\ell+12\le s+u$. Squaring, multiplying by $4096$, and using $2^s\le e=pr$ gives the result after cancelling $p$.

The [congruences](YellowbellsResidue.lean) give the following lower bounds $c_0$ on $c$. The stronger column applies when $e=2N+t$, $4\mid N$ and $2^N\equiv1\pmod p$.

| Situation | Always | Stronger column |
|---|---|---|
| Upper side or $t\ge3$ | 8 | 120 |
| Lower side, $t=1$, $u\ge3$, $p\equiv1\pmod4$ | 6 | 30 |
| Remaining lower cases at $t=1$ | 2 | 30 |

In the first row $8\mid c$. In the second, $pc\equiv6\pmod8$ and $c$ is even, so $c\equiv6\pmod8$. The stronger condition makes the same difference divisible by 15. Since $p$ is coprime to 15 at a failure, this gives $15\mid c$.

Thus $2^u r\le4096c_0^2p$ proves the estimate directly. Two [corollaries](YellowbellsComplete.lean) illustrate the gain.

* For $p\equiv1\pmod4$, odd $m,t$ with $3\le t\le\min(m,35)$ and $r=m(p-1)+t$, the sufficient condition is **$2^u m\le58{,}982{,}400$**. Here $N=(p-1)(r+m)/2$ is divisible by 4 and is a multiple of $p-1$. We use $r\le mp$ and $4096\cdot120^2=58{,}982{,}400$.
* For the third example with $p\equiv1\pmod{16}$ and $2^{(p-1)/4}\equiv1\pmod p$, take $N=((p-1)/4)(2r+7)$. Since $2r<7p$, the choices $c_0=30$ below and $c_0=120$ above give the stated widths 20 and 24.

## Independent arithmetic checks

The [arithmetic checker](check.py) excludes 450 candidate equalities and tests 18,440 synthetic quotients, 4,790 lower reconstructions across 12 combinations, and 11,957 window cases. It checks 8,856 alignments for 41 primes satisfying the quarter-period condition and 8,347 integer cutoff cases. The synthetic quotients satisfy selected congruences only.

For the first two large examples take $X=7^{215}$ and $p=1+4AX$. The third uses $X=3^{374}$ and $p=1+24AX$.

| $A$ | $r$ | $s$ | Lower test width |
|---|---|---|---|
| 2146864 | $5(p-1)+3$ | 1255 | 209 |
| 5713786 | $9(p-1)+5$ | 1259 | 203 |
| 6507 | $7(p-1)/2+1$ | 1221 | 203 |

For each tested integer $n'$ the certificates force a known prime power $F>\sqrt{n'}$ into the multiplicative order of a witness modulo every prime divisor of $n'$. This proves primality. The checker takes $F=X$ for $p$, and in the first two rows also for $z=(r-1)/(t-1)$. It then uses $F=z$ for $r$ in those rows and $F=X$ in the last. These examples do not establish the existence of admissible data or avoidance of $E$.

General composite exponents, larger lower-side widths and the unrestricted cost bound remain open. These results leave Erdős 1052 unresolved.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 13 new modules and 32 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `XanthorhizaComplete` import with original upstream objects. It rechecked all 196 constants, including 189 theorem declarations, with no omissions. Those totals include generated declarations. The axiom reports cover the 32 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `XanthorhizaComplete` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
