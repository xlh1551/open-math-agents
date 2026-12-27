# The exponent of 11 on support 41

Assume `FiveNoFive.Data n S`, $e=\nu_2(n)\ge17$, and $S=\{11,17,19,41,79\}$, the set of repeated odd prime factors. Write $\alpha=\nu_{11}(n)$. [ElecampaneComplete](ElecampaneComplete.lean) proves **$2048\mid\alpha$** with no additional hypothesis on binary odd cost.

The new step is `elc_four`, which proves $4\mid\alpha$. [Carnelian](../2026-12-27-carnelian/CarnelianBridge.lean) then gives the stronger divisibility by `cne_extra`. This leaves the multiples of 2048 on this support and the separate support containing 53 open.

## Comparing the same ratio twice

Suppose $4\nmid\alpha$. Since $\alpha$ is positive and even, it is either two or at least six. Let $U$ be the ordinary odd primes in the reduced problem, excluding 3 and the repeated primes. Write $r(U)=\prod_{q\in U}q/(q+1)$. [ElecampaneSplit](ElecampaneSplit.lean) proves that 61 and 31 are forced and that removing both leaves a set closed under the required prime divisors of $q+1$. Their contribution is $P=(31\cdot61)/(32\cdot62)$. For $j=2$ or $6$ respectively, the upper bound is

$$r(U)\le \frac23(1+2^{-17})(1+11^{-j})(1+17^{-8})^4.$$

For a lower bound, use the [Cotinus](../2026-12-27-cotinus/CotinusWeight.lean) terminal weight $Y(q)$ with the rate set to one. When $\alpha=2$, [the Cowslip comparison](../2026-12-27-crownvetch/CrownvetchCowslip.lean) assigns terminals with $11\mid q+1$ the key 43 or 373. This assignment is injective and does not increase the weight. All other terminals retain their own prime as key. Thus the product over the listed keys $Z$ bounds the contribution from terminals that map into $Z$ from below.

## The unlisted terms

For an unlisted terminal $q$, every prime divisor of $y=q+1$ lies in $\{2\}\cup A$, where $A=S\setminus\{11\}$ if $\alpha=2$ and $A=S$ otherwise. The shift is even, exceeds two, is congruent to two modulo six, and differs from 32 because 31 was removed.

[ElecampaneLedger](ElecampaneLedger.lean) and [ElecampaneRows](ElecampaneRows.lean) certify finite sets $E$ of even numbers with that same prime support which cannot be unlisted shifts. Where the residue and key tests do not suffice, the table supplies a proper divisor of $y-1$. Strict order prevents double counting. A common denominator makes the reciprocal sum an integer check.

[ElecampaneTail](ElecampaneTail.lean) uses disjointness and the Euler product to bound the sum over unlisted terminals by

$$\sum_q\frac1{q+1}\le \prod_{s\in A}\frac{s}{s-1}-\sum_{y\in E}\frac1y\le R.$$

[ElecampaneBound](ElecampaneBound.lean) combines both groups to give $r(U)\ge P(1-2R)\prod_{p\in Z}Y(p)$. In each row this lower bound strictly exceeds the upper bound.

| Exponent under the contradiction hypothesis | Keys | Excluded shifts | $R$ | Relative excess |
| --- | ---: | ---: | ---: | ---: |
| $\alpha=2$ | 27 | 374 | $182/10^6$ | over 11 ppm |
| $\alpha\ge6$ and $4\nmid\alpha$ | 37 | 415 | $609/10^6$ | over 80 ppm |

Lean checks both strict inequalities directly. [The independent check](check.py) reconstructs the tables by enumerating products, tests the witnesses and computes the stated margins with exact fractions. See [independent.log](independent.log).

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 24 matching named axiom reports. The [kernel replay](kernel.log) checked all 61 declarations, including 51 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md), [Diphylleia](../2026-12-27-diphylleia/README.md), [Dipsacus](../2026-12-27-dipsacus/README.md), [Drosera](../2026-12-27-drosera/README.md), [Dryas](../2026-12-27-dryas/README.md), [Echinops](../2026-12-27-echinops/README.md), [Eclipta](../2026-12-27-eclipta/README.md) and [Edraianthus](../2026-12-27-edraianthus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With EdraianthusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
