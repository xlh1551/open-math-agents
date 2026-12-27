# A weighted terminal inequality at cost eight

[Theorem cdr_compare](CorianderComplete.lean) turns [Coneflower's comparison](../2026-12-27-coneflower/README.md) into a necessary inequality involving only the terminal primes of two forests. It isolates the terminal estimates needed to test cost eight.

## Statement

Use the hypotheses and notation of [Coneflower](../2026-12-27-coneflower/README.md). In particular, assume `FiveNoFive.Data n S`, $e=\nu_2(n)\ge17$ and $K\le8$. The repeated odd primes are $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. The [previous lower bound](../2026-12-27-comfrey/README.md) gives $K\ge8$. The proof works for composite $e$ as well.

Let $P$ be the binary forest with 3 removed. Let $W$ contain the ordinary outside primes below $2^{21}$, removing 31 and 61 when $\nu_{11}(n)=2$. For either forest $V$ let $L(V)$ denote its terminals, namely those $q\in V$ with no child in $V$ dividing $q+1$. Define

$$\lambda=\frac{8192}{8191},\qquad Y_l(q)=\frac{q-c_l(q)}{q+1},\qquad F_l(q)=l^{\nu_2(q+1)}Y_l(q),\qquad l\in\{1,\lambda\}.$$

The two coefficients $c_l(q)$ are given in millionths by [CorianderTable](CorianderTable.lean). Outside the table use one, except that $c_\lambda(q)=0$ for all $q\ge8192$, including listed keys.

With $m,d,A,U_j$ as in Coneflower, the necessary inequality is

$$\lambda^d\left(1-\frac{51}{2^{21}}\right) A\prod_{q\in L(P)} Y_1(q)\prod_{q\in L(W)} F_\lambda(q)\le\lambda^m U_j.$$

Here $d=15$ when $\nu_{11}(n)=2$ and $d=9$ otherwise. In particular, the outside product uses the same rate as the right hand side.

## Local inequality

For a nonterminal $r$, take its least child $q$ and write $r+1=kq$. Put $u=l^{\nu_2(k)}$. The [edge inequality](CorianderEdge.lean) is

$$u(1+c_l(r))\le k\big(c_l(q)+q(u-1)\big).$$

* For a listed $q$ and $k\ge302$, check $2l\le302(c_l(q)+q(l-1))$ and use monotonicity.
* For smaller $k$, the [multiplier restrictions](../2026-12-27-chrysanthemum/ChrysanthemumForest.lean) leave forty values congruent to two modulo six and prime to five. At $k=14$ the child can be at most 7, and at $k=26$ at most 13. The [strict least-child rule](../2026-12-27-coneflower/ConeflowerStrict.lean) requires $q<31,37,43$ at $k=62,74,86$ respectively. For 7,700 of the 8,560 pairs across both rates, the inequality holds even with the parent coefficient replaced by one. For the remaining pairs the finite test verifies the displayed inequality or rules out the pair by those restrictions or a proper divisor of $kq-1$.
* For unlisted $q$ with default coefficient one, the initial inequality at $k=2$, $u=1$ is immediate. For the zero default, $2q(\lambda-1)\ge2\lambda$ suffices.

In each case the monotonicity argument uses $kq\ge2$ and $c_l(r)\le1$.

## From edges to products

The local result gives $F_l(r)\,q/(q-c_l(q))\ge1$. The least-child map is injective, and each extra factor $q/(q-c_l(q))$ is at least one. Multiplication and [cancellation](CorianderWeight.lean) therefore give

$$\prod_{q\in L(V)}F_l(q)\le l^{\sum_{q\in V}\nu_2(q+1)}\prod_{q\in V}\frac{q}{q+1}.$$

Apply this at rate one on $P$ and at $\lambda$ on $W$, then use [cnf_complete](../2026-12-27-coneflower/ConeflowerComplete.lean).

[CorianderComplete](CorianderComplete.lean) also proves that $F_\lambda(q)\ge1$ for $q\equiv1\bmod6$ with $q+1>8192$. For the four smaller or boundary candidates $7,31,127,8191$ whose shifts are powers of two, it gives the exact $Y_1$ values and proves $F_\lambda\ge Y_1$. Combining terminal factors and covering the cost vectors remain open steps.

## Verification

[check.py](check.py) tests the coefficients using rational arithmetic. For each rate and the 107 keys it independently checks the large-multiplier inequalities. The 4,280 small pairs per rate split into 523 exclusions by the multiplier restrictions, 2,716 with proper divisor witnesses, and 1,041 direct inequality checks. The last group includes all 850 prime parents. The [log](independent.log) includes the four power-of-two comparisons.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 26 matching named axiom reports. The [kernel replay](kernel.log) checked all 58 declarations, including 45 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md) and [Coneflower](../2026-12-27-coneflower/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ConeflowerComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
