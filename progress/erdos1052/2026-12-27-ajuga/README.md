# Erdős 1052 · Counting disjoint blocks below a cutoff

Fix natural numbers $K,B,L,N,m$. For every sufficiently large integer $H$, there is a finite set $W$ of endpoints in $[B+L+1,H]$ satisfying

$$
|W|^{2(m+1)}\ge H^m.
$$

Thus the number of blocks grows at least as $H^{m/(2m+2)}$. For example, $m=49$ gives exponent $0.49$. The threshold for $H$ depends on all five parameters. The proof gives any fixed exponent below $1/2$.

## What the count measures

[ajg_endpoints](AjugaComplete.lean) proves the following arithmetic properties without any hypotheses about unitary perfect numbers.

* Each $E\in W$ is 1 modulo 8, and every prime divisor of $E$ is greater than $N$ and 1 modulo 6.
* For every prime $h$ with $4h\le E+1$, we have $4h+K\lfloor\log_2 E\rfloor+L\le E$.
* If $E<F$ are in $W$, then $E+L<F$. Consequently the intervals $[E-L,E]$ are disjoint and lie entirely above $B$.

For the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md), assume **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$ and $h=\mathrm{bayHeight}(d)$. Then [ajg_blocks](AjugaComplete.lean) gives the same count and spacing with

$$
4h+K\lfloor\log_2 e\rfloor\le e
\qquad (E-L\le e\le E,\ E\in W).
$$

Only the endpoints have the stated prime-divisor restriction. The count gives no guarantee that even one block has a qualifying witness. Positive density, a general height bound, the unrestricted cost bound and Erdős 1052 remain open.

## Why one construction yields many blocks

[Agrostemma](../2026-12-27-agrostemma/README.md) produces one endpoint as a primitive norm $U^2+UV+V^2$. The [common modulus lemma](AjugaGrid.lean) keeps the period $P$ of the Chinese remainder construction. Set $V=8Y+1$ and use

$$
U_i=8(X+PVi),\qquad E_i=U_i^2+U_iV+V^2.
$$

This [translation](AjugaLine.lean) preserves coprimality with $V$ and all the required residues. The values $E_i$ increase strictly and lie in one residue class modulo $P>L$. This ensures disjointness.

For $s=\lfloor\log_2 H\rfloor$, the [scale selection](AjugaScale.lean) chooses $x=4^t$ with $64(m+1)x\le s<256(m+1)x$. For large enough $H$ this also satisfies all the sieve hypotheses. The [size estimates](AjugaGrowth.lean) allow $1\le i\le 2^a$ with $a=\lfloor s/2\rfloor-24x$. They give $E_i\le2^s$ and $m(s+1)\le2a(m+1)$. The [counting step](AjugaWindow.lean) combines these estimates and transfers the prime gap to each endpoint.

## Verification

The [independent check](check.py) tests a progression with $P=105$, $X=17$, $Y=1$, $K=1$, $L=8$ and $N=7$. Trial division checks the arithmetic conditions for 16 disjoint blocks covering 144 positions. It also tests the size and counting inequalities in 2,880 parameter cases. The [examples](independent.log) are separate from the general Lean proof.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 18 matching named axiom reports. The [kernel replay](kernel.log) checked all 80 declarations, including 72 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md) and [Agrostemma](../2026-12-27-agrostemma/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AgrostemmaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
