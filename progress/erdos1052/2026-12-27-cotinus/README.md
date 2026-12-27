# Terminal bounds at cost nine

[CotinusComplete](CotinusComplete.lean) replaces the two forest products in [Cosmos](../2026-12-27-cosmos/README.md) by lower bounds involving just their terminals. The result applies to either support at $K=9$ under the hypotheses of Cosmos. It leaves the remaining terminal estimates and the exclusion of cost nine open.

## The comparison

Let $P$ be the binary forest with 3 removed and let $W$ be the closed outside forest from Cosmos, with the selected large primes and the exceptional pair $D$ removed. For each forest $V$, write $T(V)$ for those $q\in V$ with no child in $V$ dividing $q+1$. Use the rate and factors

$$\lambda=\frac{13000}{12999},\qquad Y_l(q)=\frac{q-c_l(q)}{q+1},\qquad F_l(q)=l^{\nu_2(q+1)}Y_l(q),\qquad l\in\{1,\lambda\}.$$

[CotinusTable](CotinusTable.lean) specifies the coefficients in millionths for 133 primes. The default is one, with $c_\lambda(q)=0$ for every $q\ge13000$ including listed primes. With $m,d,G,U_j$ as in Cosmos, [cti_compare](CotinusComplete.lean) proves

$$\lambda^d\left(1-\frac5{2^{19}}\right)G(D)\prod_{q\in T(P)} Y_1(q)\prod_{q\in T(W)} F_\lambda(q)\le\lambda^m U_j.$$

## Edge check

Let $q$ be the least child of $r$, so $r+1=kq$, and put $u=l^{\nu_2(k)}$. [CotinusEdge](CotinusEdge.lean) proves

$$u(1+c_l(r))\le k\big(c_l(q)+q(u-1)\big).$$

For each listed $q$, a single test at $k=500$ and $u=l$ with the parent coefficient set to one suffices for all $k\ge500$ by monotonicity. For smaller multipliers, $k\equiv2\pmod6$ and $5\nmid k$ leave 67 values. Four separate Lean proofs check disjoint blocks of these multipliers to bound peak memory. A failed inequality needs a proper divisor of $kq-1$ or a prime $p\mid k$ outside $\{2\}\cup S$ violating $p>q$ or $p\equiv1\pmod6$. The latter prime must itself be an ordinary child. Equality $p=q$ would force $q^2\mid r+1$, excluded by the [strict least-child rule](../2026-12-27-coneflower/ConeflowerStrict.lean).

For an unlisted $q$, the default coefficient one suffices at $k=2$ and $u=1$. When $c_\lambda(q)=0$ and $q\ge13000$, use $2q(\lambda-1)\ge2\lambda$ instead.

[CotinusWeight](CotinusWeight.lean) rewrites the local inequality as $F_l(r)q/(q-c_l(q))\ge1$. The chosen children of distinct parents are distinct. Multiplying over parents and cancelling gives the terminal bound. In particular, [cti_gain and cti_last](CotinusComplete.lean) show

$$F_\lambda(q)\ge\frac{2001}{2000}Y_1(q)\quad(q=7,31,127),\qquad F_\lambda(8191)\ge1.$$

## Verification

[check.py](check.py) reads the Lean coefficients and witness lists. It independently evaluates the original product with rational arithmetic. Across both rates, 16,280 inequalities pass directly, 1,295 have proper divisor witnesses and 247 more have impossible multipliers. It also checks the four free terminal comparisons.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 34 matching named axiom reports. The [kernel replay](kernel.log) checked all 86 declarations, including 71 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md) and [Cosmos](../2026-12-27-cosmos/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CosmosComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
