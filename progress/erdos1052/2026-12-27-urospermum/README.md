# Erdős 1052 · Residue bounds on both sides of a multiple of a prime

In the restricted case below, let $e=pr$ with $p$ prime. Write $r=m(p-1)+t$ for nonnegative integers $m,t$ with $t\ge7$. Primality is required only for $p$. By [**uro_shift_examples**](UrospermumComplete.lean), **one set of at most $2^{231}$ residue classes modulo $2^{256}$** suffices for all three rows. If $e$ lies outside these classes, then $4h+s\le e+15$.

| Multiplier | Offset | Width difference |
|---|---|---|
| $m\le31$ | $7\le t\le31$ | $u\le189$ |
| $m\le511$ | $7\le t\le500$ | $u\le169$ |
| $m<2^{33}$ | $7\le t\le560$ | $u\le49$ |

In particular, $m=19$ and $t=7$ give $r=19p-12$. This illustrates what changes from [Trachelium](../2026-12-27-trachelium/README.md). Its multiplier condition uses a positive difference $r-mp$, whereas here $r-mp=t-m$ can have either sign. The uniform result retains the entire earlier range.

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad j=\lfloor\log_2 d\rfloor+1,\quad
u=|e-2j|,\quad a=\lfloor\log_2 p\rfloor.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The lower side means $2j\le e$. A failure is a pair $(e,d)$ for which the hypotheses hold and $4h+s>e+15$.

## Full range at 256 bits

[**uro_shift_at_256**](UrospermumComplete.lean) allows any nonnegative $b$ satisfying

$$
m,t<2^{b+1},\qquad u+5b\le209,\qquad 2t+5b\le1378.
$$

On the upper side also require $2(t+u)+5b\le1378$. The table uses $b=4,8,32$, respectively. The same set works for all $b$. The bound counts residue classes and gives no distribution law for actual exponents.

For a comparison using exact arithmetic, take $X=3^{374}$, $A=1625461$, $p=1+12AX$, $z=1+38AX$ and $r=1+6z$. The [arithmetic check](check.py) verifies the primality of $p,z,r$ by order certificates. For each $N$ it supplies a prime power $F=\ell^k>\sqrt N$ dividing $N-1$ and a witness $c$ with $c^{N-1}\equiv1\pmod N$ and $\gcd(c^{(N-1)/\ell}-1,N)=1$. Thus the order of $c$ modulo every prime divisor of $N$ is divisible by $F$. This excludes any prime divisor at most $\sqrt N$.

Here $p$ has 617 bits, $r=19p-12$ has 622 bits, and $s=1238$. Set $j=(e-189)/2$. Trachelium's standard cutoff is $s\le1177$. The prime product has $r>2p$, and every positive difference $r-m'p$ is at least $p-12>768$. Swapping the primes cannot give a positive difference with $m'\ge1$. The example separates the arithmetic conditions only. It supplies no $n,S,d$ and makes no assertion that this residue avoids the exceptional set.

## Two bounds as the modulus grows

For each $R\ge4$, [UrospermumShiftDensity](UrospermumShiftDensity.lean) gives a set $E\subseteq[0,2^R)$ with $|E|\le2^{31+f}$ for each row.

| Theorem | $B$ | $f$ |
|---|---|---|
| **uro_shift_uniform** | $\lfloor2R/5\rfloor$ | $\lceil7R/9\rceil$ |
| **uro_shift_uniform_wide** | $\lfloor3R/5\rfloor$ | $\lceil44R/45\rceil$ |

In each row use the corresponding [Trachelium parameters](../2026-12-27-trachelium/README.md#two-windows-at-arbitrary-precision). Outside $E$ the height estimate holds throughout that range and also under the following conditions. Choose nonnegative $b,K$ with $m,t<2^{b+1}$ and $2b+1+K=B$. Put $P=p2^K$. Require

$$
2^u<2P,\qquad 2^t<2P,\qquad r2^u\le256p\,2^{2K}.
$$

On the upper side also require $2^{t+u}<2P$. With $K=0$, [**uro_shift_data**](UrospermumShiftSize.lean) proves the height estimate directly, without an exceptional set or a bound on $m,t$ other than $t\ge7$ and the displayed size conditions.

A [sufficient logarithmic test](UrospermumShiftLog.lean) is $u+5b\le2B+5$ and $\max(u,t)\le a+K$, with $u+t\le a+K$ on the upper side. Indeed $r\le2^{b+1}p$. At $R=256$ the standard row gives $B=102$. If $s\le1177$, the preceding bounded range covers $u\le209$. Otherwise $1178\le s\le2a+b+2$ gives $2(a+K)\ge1378-5b$, proving the full 256-bit application above.

The [rate theorems](UrospermumComplete.lean) give $2^c|E|\le2^{R-1}$ for $9(c+32)\le2R$ in the standard row and $45(c+32)\le R$ in the wide row. When $31+f\ge R$, the proof may take the whole range.

## Why the shifted quotient works

For a failure with $e\ge64R$, the Kalmia equations supply $q$ with $16q^2<2^u e$. Set $D=2^u$, take $C=1$ on the lower side and $C=D$ on the upper side, and put

$$
A=1+D+2^t C,\qquad F=2^{\lfloor t/2\rfloor+(u+3)/2}.
$$

The identity $e=2N+t$ with $N=\lfloor p/2\rfloor(r+m)$ allows [reduction modulo $p$](UrospermumShiftSign.lean) because $2^N\equiv\pm1\pmod p$. After including the residue modulo 8, one of the pairs $(x,y)=(F+q,A)$ or $(q,A+F)$ satisfies $x\equiv y\pmod{8p}$.

Equality would eliminate the useful nonzero quotient. For the first pair, [comparison modulo 3 and 5](UrospermumShiftMod.lean) forces $N\equiv0\pmod4$. For the second it forces $N$ odd, and a further modulo 5 test fixes the possible phases. The [phase argument](UrospermumShiftPhase.lean) uses the earlier Lantana exclusions with $t$ in the powers of two and $N$ in the congruence tests. This rules out equality in both cases. The [room estimates](UrospermumRoom.lean) justify those exclusions using the span $u+s+K+3$.

Because $F^2=4D2^t$ and the size test uses the actual cofactor $r$, [both sides](UrospermumShiftSize.lean) are below $8P$. Thus $|x-y|=pc$ for some $0<c<2^{K+3}$. At $K=0$ this contradicts the congruence modulo $8p$.

## Counting the remaining classes

Store $m,t$, the clipped width $v=\min(u,2R)$, three bits for side, sign and orientation, and the word $w=(d-1)\bmod 2^R$. With $d_0=w+1$ the equations determine $d_0q$ modulo $2^R$ as $Dd_0^2+1$ below and $d_0^2+D$ above. [Clipping](UrospermumWord.lean) preserves both $D$ and $F$ modulo $2^R$ even when $u$ is unbounded.

After multiplying by the odd $d_0$ and choosing the orientation, the [record](UrospermumShiftWord.lean) gives $X+d_0zc\equiv Y\pmod{2^R}$ for $z=p\bmod 2^R$. By the [Limonium bound](../2026-12-27-limonium/LimoniumFiber.lean), at most $2^{K+2}$ odd $z$ are possible. Each determines $e\bmod2^R$ by [the map](UrospermumShiftCodes.lean) $z\mapsto z(m(z-1)+t)\bmod2^R$.

Since $2^{2(b+1)}2^{K+2}=2^{B+3}$, summing the [record counts](UrospermumShiftCount.lean) over $b$ gives at most

$$
(B+1)(2R+1)\cdot8\cdot776057\cdot2^{\lceil5R/18\rceil}2^{B+3}
\le2^{28+f}.
$$

The [budget](UrospermumBudget.lean) also pays for $e<64R$ with $2^f$ classes. The [union](UrospermumShiftJoint.lean) keeps the previous families, including a separate unshifted construction with the same $2^{28+f}$ allowance. The coefficient of $2^f$ is bounded by

$$
2^{30}+2^{22}+2^{13}+2^{20}+2^{22}+2^{20}+2^{26}+3\cdot2^{28}+1<2^{31}.
$$

## Scope of the improvement

The [initial unshifted construction](UrospermumPoint.lean) helped derive the quotient count. Its residue family alone adds no necessary exclusions in the nontrivial range. Indeed $r,u\le s+B$, and [Sedge](../2026-12-22/ember-next/sedge/README.md) implies $2^s\le14(s+B)^3$ at a failure. If $s\ge R-B$ then $s\ge57$ and $s+B\le5s/2$, contradicting $2^s>224s^3$ for $s\ge57$. Thus $s,u<R$ and the earlier bounded range suffices. This comparison uses Sedge separately from the Lean proof of the union. [Reed](../2026-12-22/ember-next/reed/README.md) also covers the [unshifted example with cofactor 49](UrospermumAll.lean) at every width. The shifted construction supplies the extension.

The theorem imposes no primality condition on $r$. At 256 bits the extra range beyond $s=1177$ has $u\le209$, so a failure there would have at most two prime factors counted with multiplicity by [Parsley](../2026-12-22/ember-next/parsley/ParsleyThree.lean). Since $p$ is prime and $r>1$, that would force $r$ itself to be prime. This explains why the prime pair above is useful for comparing the ranges.

The independent tests include 114,878 shifted reconstructions, 54,686 with $r<mp$, and 1,386,837 small products for the residue bound. The synthetic inputs omit the forest hypotheses, so the exact equalities counted in those tests are compatible with the proof. The unrestricted height and cost inequalities and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 25 new modules and 97 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `TracheliumAll` import with original upstream objects. It rechecked all 488 constants, including 453 theorem declarations, with no omissions. Those totals include generated declarations. The 97 named theorem reports cover 70 new results and 27 selected earlier proofs in UrospermumPrior. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `TracheliumAll` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
