# Erdős 1052 · At least $H^{m/(m+1)}$ disjoint blocks

For any fixed natural numbers $K,B,L,N,m$ and **every sufficiently large integer $H$**, there exists a finite set $W\subseteq[B+L+1,H]$ such that

$$
|W|^{m+1}\ge H^m.
$$

Taking $m=99$ gives at least $H^{0.99}$ disjoint blocks, each with $L+1$ integer positions. Any fixed exponent below 1 is possible. The threshold for $H$ depends on all five parameters. This strengthens the [one-coordinate count](../2026-12-27-ajuga/README.md), which gave exponents below $1/2$.

## What is proved

[alc_endpoints](AlchemillaComplete.lean) gives the count **unconditionally** with three additional properties.

* Each $E\in W$ is 1 modulo 8. Every prime divisor $p$ of $E$ satisfies $p>N$ and $p\equiv1\pmod6$.
* For every prime $h$ with $4h\le E+1$ we have $4h+K\lfloor\log_2 E\rfloor+L\le E$.
* If $E,F\in W$ and $E<F$, then $E+L<F$. Hence the blocks $[E-L,E]$ are disjoint.

[alc_blocks](AlchemillaComplete.lean) applies this count to the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md). Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$ and $h=\mathrm{bayHeight}(d)$. At every width we have

$$
4h+K\lfloor\log_2 e\rfloor\le e
\quad\text{if}\quad E-L\le e\le E\ \text{for some } E\in W.
$$

Indeed, the earlier case analysis gives primality of $h$ and $4h\le e+1$. The logarithm is monotone and $E-e\le L$.

**Scope.** The count is of arithmetic endpoints. Each meets the [necessary prime-divisor condition](../2026-12-27-adenium/README.md), which need only hold at the top of a block. Whether any block contains a qualifying witness remains open. The count gives no positive lower density. The general height and cost estimates and Erdős 1052 remain open.

## The two-coordinate argument

Keep the modulus $P$ and coordinates $X,Y$ from [Ajuga](../2026-12-27-ajuga/AjugaGrid.lean). Use all $1\le i,j\le J$ with

$$
U_i=8(X+Pi),\qquad V_j=8(Y+Pj)+1,\qquad
E_{ij}=U_i^2+U_iV_j+V_j^2.
$$

All these values [preserve the residues](AlchemillaPoint.lean) used to exclude nearby prime heights. Distinct values are separated by at least $P>L$. The construction requires coprime coordinates, and different pairs can give the same value. The proof controls both losses.

### At least half the pairs have coprime coordinates

Common prime divisors exceed the sieve threshold $x$ and do not divide $8P$. For $x<p\le J$, divisibility selects at most one residue class of each index. The [number of pairs](AlchemillaSmall.lean) excluded by $p$ is at most $4J^2/p^2$. An [integer summation argument](AlchemillaTail.lean) bounds their union by $4J^2/x$.

For $p>J$ there is [at most one excluded pair per row](AlchemillaLarge.lean). The bound $0<U_i\le J^2$ allows only one distinct such prime for each $i$, and that prime divides at most one $V_j$. Since $x\ge16$ and $J\ge4$, the two losses [sum to at most half the square](AlchemillaMany.lean).

### At most $2^{\omega(E)}$ coprime pairs give the same value

Here $\omega(E)$ counts distinct prime factors. Fix one representative of $E$. At each prime $p\mid E$ the ratio $U/V$ is a [root of $T^2+T+1$](AlchemillaLocal.lean) modulo $p$. Record the subset of primes at which the ratio agrees with that of the fixed representative. Two pairs with the same subset have the same ratio at every such prime, since the quadratic has at most two roots.

For two such pairs $(U,V)$ and $(A,B)$, the key [recovery step](AlchemillaRecover.lean) also handles repeated prime factors. We have

$$
(UB-AV)(UB+AV+VB)=E(B^2-V^2).
$$

No prime dividing $E$ divides the second factor. Otherwise $p\mid 2U+V$, contradicting $4E=(2U+V)^2+3V^2$ since $p>3$ and $p\nmid V$. Hence $UB\equiv AV\pmod E$. Both products are below $E$, so they are equal. Coprimality recovers the pair uniquely.

### Converting this to a count

Write $s=\lfloor\log_2 H\rfloor$ and $d=64(m+1)$. The [choice of scale](../2026-12-27-ajuga/AjugaScale.lean) gives $dx\le s<4dx$ with $x\ge 2^{4d}$. Set $a=\lfloor s/2\rfloor-16x$ and $J=2^a$. The [size estimates](AlchemillaSize.lean) give $E\le 2^s$. As each prime factor exceeds $x$, the [multiplicity bound](AlchemillaFiber.lean) gives $2^{\omega(E)}\le2^x$. Thus

$$
2^{2a}\le |W|\,2^{x+1},\qquad
m(s+1)+(x+1)(m+1)\le2a(m+1).
$$

[Combining these inequalities](AlchemillaCount.lean) proves the desired count. The [last step](AlchemillaWindow.lean) ensures that all the endpoints satisfy the same prime-height bound.

## Verification

The [independent checks](check.py) test a reduced $900\times900$ square, the prime-subset encoding on 164,306 primitive pairs with coordinates at most 600 and norm coprime to 3, and 972 size estimates. The [results](independent.log) include 55,211 distinct norms with maximum multiplicity 16. The small examples test individual steps. Lean verifies the general result.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 37 matching named axiom reports. The [kernel replay](kernel.log) checked all 110 declarations, including 96 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md) and [Ajuga](../2026-12-27-ajuga/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AjugaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
