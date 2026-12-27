# Erdős 1052 · A single exceptional set for every admissible multiplier

[**tth_at_256**](TithoniaAll.lean) gives one set $F$ of at most $2^{170}$ **distinct exponents** for the restricted case below. Outside $F$, the height inequality $4h+s\le e+15$ holds whenever

- $e=pr$ with primes $p,r$ and $r=mp+g$ for integers $m,g\ge1$,
- $u\le256$, and
- writing $w=m+g-1$, either $u+w\le512$ or both $2j\le e$ and $w\le512$.

The window itself gives $m\le512$. This removes the separate $m\le31$ condition in the [Tagetes count](../2026-12-27-tagetes/README.md) without raising the bound or imposing a cutoff on $e$. For example, $m=256$ permits $g\le257$ on the lower side and $g\le257-u$ on the upper side. If several choices work, their common exponent counts once.

## Assumptions

Work in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md) with **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the forest reached from the ordinary prime divisors of $d$ has zero odd cost. Write

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. A pair $(e,d)$ is exceptional if some $n,S$ under these hypotheses give $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean). The lower side means $2j\le e$.

[**tth_close_256**](TithoniaCover.lean) constructs the exact set for **TthClose**, the union of [RdkClose 256](../2026-12-27-rudbeckia/RudbeckiaCover.lean) and the exceptional pairs above with $m\ge3$, projected to $e$. In particular it retains the earlier case $p<r<2p$ with $u+2(2p-r)\le281$. The theorem **tth_contains** includes all of **TgtClose 256**. [**tth_all_256**](TithoniaAll.lean) gives the containment for every positive $m$.

## Ruling out a zero in the recurrence

Consider a failure with $p\ge2^{370}$ and $3\le m\le512$. It supplies a quotient $q$ with $16q^2<2^u pr$. Write $T=2^{w/2}$ and $H=2^{(u+1)/2}$. Here $w$ is even and $u$ odd. On the lower side, for even $m\ge4$, the [earlier elimination](../2026-12-27-tagetes/TagetesEliminate.lean) makes $r$ divide

$$
P_m(y)=J^m-yS_m+y^2(-L)^m,\qquad
S_0=2,\quad S_1=W,\quad S_{i+2}=WS_{i+1}+JL S_i.
$$

Here $y=\pm T$, $J=m/\gcd(m,4)$ and $W=JH$. The integer $L$ comes from the signed quotient equation below. If $P_m(y)=0$, every prime divides it and this step cannot bound the number of possible $r$. The key step is to deduce a necessary condition for a zero at **any** positive degree.

[Reduce powers](TithoniaReduction.lean) modulo $X^2-WX-JL$, writing $X^i=A_iX+B_i$. Then $S_i=WA_i+2B_i$. Put $c=J^m-yB_m$ and $x=yA_m$. From $P_m(y)=0$ the [quadratic identity and induction](TithoniaRoot.lean) give

$$
c^2=Wcx+JLx^2,\qquad x\ne0,\qquad (Jx)^m=yc^m.
$$

Indeed if $-L\le J$, then $A_m>0$ by induction. Otherwise $x=0$ would force $J^m=y^2(-L)^m$, impossible since $|y|>1$. Comparing powers of two in $(Jx)^m=yc^m$ gives $m\mid w/2$ and $Jx=zc$ for some $z=\pm2^{w/(2m)}$. Substitution into the quadratic identity yields the [obstruction](TithoniaScale.lean)

$$
w/2=mk,\qquad z=\pm 2^k,\qquad z^2L=J(1-zH),\qquad z^2\mid J
$$

for some $k\ge1$. For even $m$ this gives $m=4J$, $4^{k+1}\mid m$ and $g=1+(2k-1)m$.

Write $D=T^2-\sigma HT$ with $\sigma=\pm1$. For a signed integer $n_0$, the lower equation now reads

$$
L=JD-gn_0,\qquad q=1+2^u+2D+8pn_0.
$$

The [signed comparison](TithoniaSigned.lean) uses $H,g\le p$, the bound on $q$ and $|L|\le JH$ to give $|D|\le(g+1)H$. Since $T>2(g+1)$, [spacing of powers of two](TithoniaSpacing.lean) forces $H=T$ and $\sigma=1$. Thus $D=0$. As $g$ is coprime to $J$, the obstruction gives $g\mid 1-z2^{mk}$.

- For $k=1$, $g=m+1$. The positive sign would give $g\mid 2^g-1$. At the least prime divisor of $g$, the order of $2$ must divide $g$ and be smaller than that prime, which forces the impossible order $1$. The negative sign forces $q<0$ using $p\ge H$. [Both arguments](TithoniaUnit.lean) hold for arbitrary $m$ under the stated hypotheses.
- For $k\ge2$, necessarily $64\mid m$. With $m\le512$, the only possibilities are $k=2$ and the eight multiples of 64, or $k=3$ and the two multiples of 256. [Direct checks](TithoniaCandidates.lean) exclude both signs in each case.

[**tth_positive_rows**](TithoniaPositive.lean) combines this argument with the earlier upper-side bound. Under its witness hypotheses the result applies to every even $m\ge4$ with $m\le512$ or $64\nmid m$, without requiring $u\le256$. The count below uses $u\le256$.

## Counting signed indices

For $3\le m\le512$ and $p<2^{370}$ the small-prime estimate gives $s\le749$. For $p\ge2^{370}$ write $C=1$ on the lower side and $C=2^u$ on the upper side. The [witness](TithoniaWitness.lean) supplies

$$
q+E+8pb=1+2^u+2CT^2+F+8pa,
$$

where $(E,F)$ equals $(2HT,0)$ or $(0,2HT)$ and at least one of $a,b$ vanishes. Put $v=512-w$ on the lower side and $v=512-w-u$ on the upper side. Then $CT^2=2^{512-v}$. The [parity of $v$](TithoniaSlack.lean) recovers the side, and $g=513-v-(v\bmod2)u-m$.

Since $q<6pH$, $T\le p$, $H\le2^{128}$ and $2CT^2\le8p\cdot2^{\max(140-v,0)}$, the [two index bounds](TithoniaIndex.lean) are

$$
a<2^{128},\qquad b<2^{128}+2^{\max(140-v,0)}.
$$

For each sign pair there are 128 possible odd widths and 513 possible values of $v$. Summing the two index ranges over $v$ bounds the [number of records](TithoniaCount.lean) per sign pair by

$$
Q=128\big(2\cdot513\cdot2^{128}+2^{141}+513\big).
$$

Every record arising from a failure gives a positive multiple of $r$ smaller than $2^{5m\cdot370}$. It admits at most $5m$ distinct prime divisors $r\ge2^{370}$, and each determines $p$. The [odd multiplier proof](../2026-12-27-solidago/SolidagoWitness.lean) fixes both signs. There is one sign pair for odd $m$ and at most four for even $m$. [Pairing consecutive multipliers](TithoniaMany.lean) gives

$$
5\sum_{i=0}^{254}\big((3+2i)+4(4+2i)\big)=1{,}643{,}475.
$$

The small-prime set, the remaining earlier cases and the new records together cost at most

$$
2^{169}+(320\cdot257\cdot513+224\cdot257\cdot141)2^{140}
+1{,}643{,}475\,Q\le2^{170}.
$$

The independent calculation tests 622,080 synthetic quadratic reductions including 395 algebraic zeros, both sign exclusions and 57,024 admissible width, side and offset triples. The zeros test the algebra in isolation. No actual exceptional pair is asserted. The wider uniform residue tests still have their earlier multiplier limits. The general height inequality and Erdős 1052 remain open.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 17 new modules and 45 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `TagetesAll` import with original upstream objects. It rechecked 235 constants, including all 212 theorem declarations. It omitted one compiler-generated partial recursion helper. These totals include generated declarations. The axiom reports cover the 45 named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `TagetesAll` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
