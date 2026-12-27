# Necessary tests at cost ten

[Crownvetch](../2026-12-27-crownvetch/README.md) gave $K\ge10$ in the two remaining restricted cases of Erdős 1052. The theorem `cyp_tests` in [CryptanthusTests](CryptanthusTests.lean) shows that equality forces one common assignment to pass a family of finite tests. Excluding all assignments is a separate step.

Assume `FiveNoFive.Data n S` and $e=\nu_2(n)\ge17$. In particular $S=\{11,17,19,t,79\}$, with $t=41$ or $53$, is the set of repeated odd prime factors of the unitary perfect number $n$, and $5\nmid n$. We allow composite $e$. Let $T$ be the forest starting at the ordinary prime divisors of $2^e+1$ and following ordinary prime divisors of $q+1$ at each vertex $q$. Ordinary primes are odd prime divisors of $n$ outside $S$. Write

$$h_s=\sum_{q\in T}\nu_s(q+1),\quad K=\sum_{s\in S}h_s,\quad
M=\prod_{s\in S}s^{h_s},\quad m=e+1-\sum_{q\in T}\nu_2(q+1).$$

## Outside primes

At $K=10$, the inequalities $11^{10}\le M\le79^{10}$ and $M<2^m<2M$ give $35\le m\le64$. [CryptanthusRoot](CryptanthusRoot.lean) uses

$$2^{64}\cdot90000^{59}\le2^{1045}<17^{256}$$

to select one large ordinary prime from each required repeated-base shift. There are at most 59 ordinary candidates in the outside forest. The selected primes exceed 90000 by their residue class and cost at most $5/90000$ in the product estimate. All other large ordinary primes stay available for the terminal bounds.

Let $a$ mean $\nu_{11}(n)=2$ and $b$ mean $4\nmid\nu_{11}(n)$. When $b$ holds, we select four primes and take out the pair $31,61$ as well. Otherwise we select five. This reserves $d=15$ or $10$ places respectively. [CryptanthusFree](CryptanthusFree.lean) records **exactly** the free leaves $C$ of the remaining outside forest among $\{7,31,127\}$. For $b$ true, $31\notin C$. Let $f$ be their product of weighted factors and $z$ their product of unweighted $Y$ factors. Then $0<z\le f$. The weighted outside free product is at least $f$, and the binary free product multiplied by $z$ is at least the common floor $H$ from Crownvetch.

## Paid primes and the tests

[CryptanthusKeys](CryptanthusKeys.lean) uses the image $X$ of the paid binary primes under the Crownvetch key map. In the low case $a$, the key 373 can stand for a different prime. It consumes just one unit at 11 in the common comparison. For any finite $F$ containing $\{37,43,67\}$, take $E=X\cap F$. Subtract the label counts of $E$ from $h$ to get $g$. The counts never exceed $h$.

[CryptanthusTiers](CryptanthusTiers.lean) deletes every price with code $3q+j$, $0\le j<3$, for $q\in F$. Deletion preserves the ordering of the tables and the prices at surviving codes. The filtered tables give lower bounds $C_A(g,F)$ and $C_Y(g,F)$ for the remaining products. Write $x,u,y$ for the products of $A,B,Y$ on $E$. Use the Crownvetch rate $\lambda=13000/12999$, pair factor $P_b$, baseline $B_0$, and upper bound $U$ (the function `cwlBound`). Put $W=\lambda^d(1-5/90000)P_bB_0$ and $r=2^{m+1}/(3M)$. Then $r<1$ and

$$Wrf\le Uu,\qquad WHfxC_A(g,F)\le Uz,\qquad HyC_Y(g,F)\le r(1+2^{-30})z.$$

The same $C$ and $X$ work for every $F$. Two cheaper initial bounds use the full $A$ tables, first without $f,z$ and then with them.

## Verification

[check.py](check.py) checks the height and reserve arithmetic, the outside subsets and the 1001 possible products per support. The ratio condition retains 576 products for 41 and 583 for 53.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 50 matching named axiom reports. The [kernel replay](kernel.log) checked all 96 declarations, including 81 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md) and [Crownvetch](../2026-12-27-crownvetch/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CrownvetchComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
