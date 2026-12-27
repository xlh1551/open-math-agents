# A necessary inequality at forest cost five

[cin_complete](CinerariaComplete.lean) combines the weighted estimate of [Chrysanthemum](../2026-12-27-chrysanthemum/README.md) with the number of powers of two available outside the binary forest. It holds under the [Chive hypotheses](../2026-12-27-chive/README.md), including $e=\nu_2(n)\ge17$, with $K=5$. It leaves the task of proving a sufficiently large lower bound for the two terminal products.

## Statement

Write $S$ for the five repeated odd primes, $T$ for the binary forest, $P=T\setminus\{3\}$ and $O$ for all odd prime factors of $n$ outside $T$. Set

$$m=e+1-\nu_2\left(\prod_{q\in T}(q+1)\right),\qquad Q=2^{32},\qquad \lambda=1251/1250.$$

Let $a$ indicate that $4\nmid \nu_{11}(n)$. Take $W$ to be the primes below $Q$ in $O\setminus S$, omitting 31 and 61 when $a$ holds. The [closure proof](CinerariaOutside.lean) shows that $P$ and $W$ are disjoint and $W$ is closed under ordinary children away from 3. In the exceptional case the shifts at 11 and 61 already account for 61 and 31 respectively. No further parent in $W$ can have either as a child.

Use the terminal sets $L$ and factors $Y,F$ from Chrysanthemum. Let $H(7)=Y_1(7)$ and $H(q)=F_\lambda(q)$ elsewhere. Put

$$X=\prod_{q\in L(P)}Y_1(q),\qquad Y=\prod_{q\in L(W)}H(q).$$

| Condition | $d$ | $j$ | $C$ |
|---|---:|---:|---:|
| $4\mid\nu_{11}(n)$ | 10 | 4 | 1 |
| $4\nmid\nu_{11}(n)$ | 15 | 2 | $31\cdot61/(32\cdot62)$ |

Then

$$\boxed{\lambda^d(1-32/Q)CXY \ \le\ \lambda^m U_j},\qquad
U_j=\frac23(1+2^{-17})(1+11^{-j})(1+17^{-4})^4.$$

## Why the two exceptional primes matter

At cost five, $2\cdot2^m<3M$ and $M\le79^5$, so $|O|\le m\le32$. At most 27 primes of $O$ lie outside $S$. For each high repeated base, its shifted power exceeds $2^{1025}$. If all its ordinary suppliers were below $Q$, their product with the available powers of two would be at most $2^{32}Q^{27}<2^{1025}$. [cin_root and cin_reserve](CinerariaRoot.lean) therefore reserve a distinct large supplier and the base itself for each high base.

Let $b$ indicate $8\nmid\nu_{17}(n)$ and $v(W)=\sum_{q\in W}\nu_2(q+1)$. The high bases number $5-a-b$, treating flags as zero or one. When $a=1$, the shifts at 11, 31 and 61 consume at least seven additional powers of two. [cin_budget](CinerariaReserve.lean) gives

$$v(W)+d\le m+2b.$$

When $b=1$, the prime 7 is a terminal of $W$. Since $F_\lambda(7)\ge\lambda^2Y_1(7)$, [cin_credit](CinerariaComplete.lean) accounts for the extra two powers. The resulting inequality is independent of $b$.

## Product comparison

For $R(V)=\prod_{q\in V}q/(q+1)$ and $x_s=s^{\nu_s(n)}$, [cin_identity](CinerariaIdentity.lean) gives the exact relation

$$R(P)R(O\setminus S)=\frac23(1+2^{-e})\prod_{s\in S}(1+1/x_s).$$

This identity requires neither $K=5$ nor $e\ge17$. The [upper bound](CinerariaCap.lean) uses $x_{11}\ge11^j$ and the four other powers at least $17^4$. The [tail estimate](CinerariaTail.lean) gives $R(O\setminus S)\ge(1-32/Q)C R(W)$. Multiplying these estimates with the weighted terminal inequality and cancelling the factor from 7 proves the claim.

## Independent checks

[check.py](check.py) verifies the numerical cutoffs, the four reserve counts, the exceptional factors and the upper bounds by exact arithmetic. It also enumerates the possible products of five labels. The preliminary comparison retains 78 products for $t=41$ and 73 for $t=53$. These [counts](independent.log) are arithmetic checks. They do not settle cost five.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 30 matching named axiom reports. The [kernel replay](kernel.log) checked all 70 declarations, including 62 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md) and [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ChrysanthemumComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
