# A second exhausted prime for every remaining assignment

Assume `FiveNoFive.Data n S`, $e=\nu_2(n)\ge17$ and odd cost $K=11$ in the binary forest $T$. Let $V$ be the paid binary terminals whose shifts $q+1$ are at most 32,768. The remaining charges are $g_s=\sum_{q\in T\setminus V}\nu_s(q+1)$ at the five support primes $S=\{11,17,19,53,79\}$. [Diphylleia](../2026-12-27-diphylleia/README.md) gives 50 possible pairs of charge vector and $V$, all with $g_{11}=0$.

## Primes above the first cutoff

[DipsacusSieve](DipsacusSieve.lean) enumerates shifts built from 2 and the five support primes through 262,144. For $32768<q+1\le262144$, after checking the residue modulo six, the presence of a support prime, and divisors ruling out composite $q$, 18 candidates suffice. Remove candidates whose charge at any support prime, capped at three, exceeds the remaining charge there. Denote this set by $P(g)$.

[DipsacusBound](DipsacusBound.lean) proves that the remaining binary paid product is at least

$$\left(\prod_{q\in P(g)}\frac{q-1}{q+1}\right)
  \left(\frac{262143}{262145}\right)^{\sum_{s\in S}g_s}.$$

Every factor lies in $(0,1]$. Thus including every eligible intermediate candidate and keeping the full exponent for larger shifts is safe even though some leftover charges could be spent elsewhere.

## Consequences

[DipsacusComplete](DipsacusComplete.lean) tests this lower bound in the binary inequality and proves membership of the actual data in the filtered table.

| Exponent at 11 | Previous assignments | Remaining assignments | Projections onto the 18 flags | Distinct vectors |
|---|---:|---:|---:|---:|
| $\alpha=2$ | 32 | 24 | 11 | 4 |
| $4\mid\alpha$ | 18 | 7 | 6 | 5 |

For each surviving assignment, all $q\in T\setminus V$ have $11\nmid q+1$ and avoid a second common prime, either 17 or 19. The total remaining charge is at most two in the first case and one in the second. In the second case $3391\in V$ as well. These restrictions apply to nonterminals as well as the larger paid terminals.

[check.py](check.py) independently generates the 428 smooth numbers, tests primality by trial division and recomputes both stages using rational arithmetic. [independent.log](independent.log) records each remaining vector, $V$ and residual charges. The 31 assignments still require further analysis.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 3 modules and 10 matching named axiom reports. The [kernel replay](kernel.log) checked all 29 declarations, including 21 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md) and [Diphylleia](../2026-12-27-diphylleia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With DiphylleiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
