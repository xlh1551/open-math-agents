# Bounding the terminals whose shifts are powers of two

[The comparison at cost five](../2026-12-27-cineraria/README.md) involves products over the terminal primes of two disjoint forests $P,W$. Here we account for every terminal $q$ with $q+1$ a power of two. This removes those primes from the comparison even though there is no a priori bound on their size.

Use the [Chive hypotheses](../2026-12-27-chive/README.md) with $e\ge17$ and assume $K=5$. Keep $a,m,d,Q,C,\lambda,U_j$ as in Cineraria. Write $P^+,W^+$ for the terminals in each forest with some $s\in S$ dividing $q+1$. The [support lemma](CistusTerminals.lean) restricts all prime divisors of a terminal shift to $\{2\}\cup S$. Hence every other terminal has $q+1=2^i$.

## One product for both forests

Each such terminal is 1 modulo 6, so $i$ is odd. Through $i=13$ the possibilities are 7, 31, 127 and 8191. The [transfer lemma](CistusFree.lean) bounds each applicable outside factor from below by the binary factor $Y_1(q)$. Disjointness allows us to use this lower bound just once per prime across the two forests.

| $q$ | $Y_1(q)$ |
|---|---:|
| 7 | $1607319/2000000$ |
| 31 | $3043421/3200000$ |
| 127 | $15868421/16000000$ |
| 8191 | $2047618421/2048000000$ |

These factors are at most one, so missing primes may be included when taking a lower bound. When $a$ holds, 31 is absent from both forests and already accounted for in $C$. In that case we omit its factor.

For all larger shifts, $Y_1(q)\ge1-2/(q+1)$. The product deficit is at most the sum of the deficits. Distinct primes give distinct exponents, so the [tail bound](CistusTail.lean) is

$$1-2\sum_{i=15,17,\ldots}2^{-i}=\frac{12287}{12288}.$$

## Remaining inequality

Let $F_a$ be the product of this last fraction and the applicable small factors. [cis_complete](CistusComplete.lean) gives

$$\lambda^d (1-32/Q) C F_a
 \left(\prod_{q\in P^+}Y_1(q)\right)
 \left(\prod_{q\in W^+}H(q)\right)
 \le \lambda^m U_j.$$

The remaining task is to bound the two displayed products using the multiplicities of the repeated primes. This result alone leaves cost five open.

[check.py](check.py) uses trial division and exact fractions to check the small cases, the geometric remainder and both values of $F_a$. See [independent.log](independent.log).

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 21 matching named axiom reports. The [kernel replay](kernel.log) checked all 41 declarations, including 34 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md) and [Cineraria](../2026-12-27-cineraria/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CinerariaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
