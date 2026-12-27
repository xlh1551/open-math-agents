# Odd cost is at least twelve in the five-prime branch

[EdraianthusComplete](EdraianthusComplete.lean) proves the following theorem in the `FiveSeedForest` namespace.

```lean
theorem edw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    12 ≤ oddCost S (sourceForest n S 2)
```

Here `Data` is `FiveNoFive.Data`. The repeated odd primes form $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. The binary forest $T$ starts from the ordinary prime divisors of $2^e+1$ with $e=\nu_2(n)$ and follows ordinary prime divisors of $q+1$. An ordinary prime is an odd prime divisor of $n$ outside $S$. The odd cost is

$$K=\sum_{s\in S}\sum_{q\in T}\nu_s(q+1).$$

[Cyclamen](../2026-12-27-cyclamen/README.md) proved $K\ge11$. [Cymbidium](../2026-12-27-cymbidium/README.md) showed that equality requires $t=53$. If equality held, [Eclipta](../2026-12-27-eclipta/README.md) would put the charge vector and paid binary terminals in one of seven rows and force that row's search to return true. All seven return false. This leaves higher costs open and does not settle Erdős problem 1052.

## Keeping every feasible path

The [exact suffix bound](../2026-12-27-echinops/EchinopsSuffix.lean) takes the minimum over skipping and taking each candidate, subject to the remaining budget. Recomputing this minimum throughout the search would repeat work. [EdraianthusTables](EdraianthusTables.lean) supplies a lower bound for every suffix at budgets 0 through 37. Each row packs 38 integers in base $10^9$, with values scaled by $10^8$.

For $F=58000/58001$, an empty suffix has entry at most $F^d$. For a candidate $p$ of cost $c$, its entry at budget $d$ must be at most the next suffix's entry at $d$. When $c\le d$ it must also be at most $p/(p+1)$ times that next suffix's entry at $d-c$. [EdraianthusBound](EdraianthusBound.lean) proves that these local checks imply the lower bound by induction.

[EdraianthusSearch](EdraianthusSearch.lean) proves that using this smaller bound preserves any path that could have passed the exact search. At a leaf the ratio and denominator comparisons remain exact. The six low rows and the one high row are checked separately by Lean's kernel.

## Independent arithmetic

[check.py](check.py) constructs the lists by trial division, represents available children by bit sets and verifies each packed digit against the recurrence with downward rounding. It runs the search with both exact and packed bounds. The counts in [independent.log](independent.log) are diagnostic. The proof uses the Boolean evaluations and the preservation theorem above.

| Row | Candidates | States | Leaves reaching the denominator test | Survivors |
| --- | ---: | ---: | ---: | ---: |
| Low 1 | 66 | 2,451 | 81 | 0 |
| Low 2 | 73 | 7,933 | 418 | 0 |
| Low 3 | 73 | 897 | 32 | 0 |
| Low 4 | 73 | 4,320 | 231 | 0 |
| Low 5 | 44 | 174 | 4 | 0 |
| Low 6 | 46 | 434 | 9 | 0 |
| High 1 | 75 | 509 | 6 | 0 |
| **Total** | | **16,718** | **781** | **0** |

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 11 modules and 30 matching named axiom reports. The [kernel replay](kernel.log) checked all 93 declarations, including 72 theorem declarations with no omitted proofs. The replay excluded these compiler-generated partial recursion helpers, `FiveSeedForest.edwTable._unsafe_rec`, `FiveSeedForest.edwWalk._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md), [Diphylleia](../2026-12-27-diphylleia/README.md), [Dipsacus](../2026-12-27-dipsacus/README.md), [Drosera](../2026-12-27-drosera/README.md), [Dryas](../2026-12-27-dryas/README.md), [Echinops](../2026-12-27-echinops/README.md) and [Eclipta](../2026-12-27-eclipta/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With EcliptaComplete, EcliptaSearch and their imports already available, use `PREBUILT=1 bash verify.sh`.
