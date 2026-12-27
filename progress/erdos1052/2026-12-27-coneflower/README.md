# A strict least-child bound and the cost-eight comparison

[cnf_strict](ConeflowerStrict.lean) sharpens the multiplier restriction for ordinary children at **any** cost. [cnf_complete](ConeflowerComplete.lean) extends the [Coleus comparison](../2026-12-27-coleus/README.md) to cost eight, using a smaller cutoff for large primes. [Comfrey](../2026-12-27-comfrey/README.md) already proves $K\ge8$ in this setting. Cost eight remains possible here.

## Strict least-child bound

In a [closed set](../2026-12-27-chrysanthemum/ChrysanthemumForest.lean) of ordinary primes away from 3, let $q$ be the least child of $r$, so $r+1=qk$. Every odd prime $p\notin S$ dividing $k$ is also a child. Hence $q\le p$. Equality would force $q^2\mid r+1$, contradicting the exponent-one bound for ordinary children from [Clover](../2026-12-27-clover/README.md). Thus $q<p$.

In particular $k=62,74,86$ force $q<31,37,43$, respectively. The last test rules out $r=3697$ and $q=43$ even though both primes meet the congruence restrictions. Indeed $3697+1=2\cdot43^2$.

## Statement of the comparison

Assume `FiveNoFive.Data n S` with $e=\nu_2(n)\ge17$. In particular, $n$ is unitary perfect with $5\nmid n$ and the odd primes occurring with multiplicity at least two are $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. See [Clover](../2026-12-27-clover/README.md) for the other restrictions. The argument allows composite $e$.

Assume also $K\le 8$ for the cost defined below. Let $T$ be the binary forest, starting from ordinary prime factors of $2^e+1$ and following ordinary prime factors of $q+1$ from each $q$. Ordinary here means an odd prime factor of $n$ outside $S$. Define

$$K=\sum_{s\in S}\sum_{q\in T}\nu_s(q+1),\qquad m=e+1-\sum_{q\in T}\nu_2(q+1),\qquad P=T\setminus\{3\}.$$

Write $O$ for the prime factors of $n$ outside $\{2\}\cup T$. Let $W$ consist of the ordinary primes in $O$ below $Q=2^{21}$, removing $31,61$ if $\nu_{11}(n)=2$. [ConeflowerOutside](ConeflowerOutside.lean) proves that $W$ is closed under ordinary children other than 3, disjoint from $P$, and that $31,241,967$ are absent from $P\cup W$ in that case.

Write $v=\sum_{q\in W}\nu_2(q+1)$ and $G(V)=\prod_{q\in V}q/(q+1)$. Use the following constants.

| $\nu_{11}(n)$ | $j$ | $d$ | $A$ |
|---|---:|---:|---:|
| 2 | 2 | 15 | $31\cdot61/(32\cdot62)$ |
| at least 4 | 4 | 9 | 1 |

Let $U_j=\frac23(1+2^{-17})(1+11^{-j})(1+17^{-4})^4$. For any rational $\lambda\ge1$ and $z\le\lambda^vG(P)G(W)$ the following inequality is necessary.

$$\lambda^d\left(1-\frac{51}{2^{21}}\right) A z\le\lambda^m U_j,\qquad v+d\le m\le51.$$

## Proof

1. [ConeflowerRoot](ConeflowerRoot.lean) bounds $m$ using $2\cdot2^m<3\cdot79^8\le2\cdot2^{52}$. Consequently $O$ has at most 51 elements, with at most 46 outside $S$. For each $s\in S\setminus\{11\}$, Clover gives $256\mid\nu_s(n)$. Its shift $s^{\nu_s(n)}+1$ exceeds $2^{1025}$, and none of its odd factors in $O$ belongs to $S$. If all ordinary suppliers were below $Q$, their product with the available power of two could reach at most $2^{51}Q^{46}=2^{1017}$. Each of the four bases therefore has a large ordinary supplier. These suppliers are distinct.
2. [ConeflowerReserve](ConeflowerReserve.lean) counts the four bases and four suppliers, then adds one power of two for the shift at 11. If its exponent is two, $11^2+1=2\cdot61$ forces the chain through 61 and 31. Their shifts consume another six powers of two. Thus $v+d\le m$.
3. [ConeflowerTail](ConeflowerTail.lean) bounds the product of the omitted large factors from below by $1-51/Q$. Reinstating the removed pair contributes $A$. The full ordinary ratio is at most $U_j$ by [CloverUpper](../2026-12-27-clover/CloverUpper.lean). Multiplication by $\lambda^{v+d}\le\lambda^m$ now gives the result.

## Verification

[check.py](check.py) verifies the numerical height and tail bounds, enumerates the products of eight labels from each support, checks the exponent ranges at a sample rational rate and tests the three special multipliers. The [Lean proof](ConeflowerComplete.lean) treats every rational rate at least one.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 20 matching named axiom reports. The [kernel replay](kernel.log) checked all 43 declarations, including 40 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md) and [Comfrey](../2026-12-27-comfrey/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ComfreyComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
