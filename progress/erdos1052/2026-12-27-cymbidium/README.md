# Equality at eleven forces the support containing 53

Let $n$ and $S$ satisfy `FiveNoFive.Data n S` and assume $e=\nu_2(n)\ge17$. In these restricted cases of Erdős 1052 the repeated odd prime factors are $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. The binary forest $T$ starts at the ordinary prime divisors of $2^e+1$ and follows ordinary prime divisors of each shift $q+1$. Ordinary primes are the odd prime divisors of $n$ outside $S$. Write $\alpha=\nu_{11}(n)$ and

$$K=\sum_{s\in S}\sum_{q\in T}\nu_s(q+1).$$

[Cyclamen](../2026-12-27-cyclamen/README.md) proved $K\ge11$. [CymbidiumComplete](CymbidiumComplete.lean) proves three consequences of the uniform comparison in [Cypripedium](../2026-12-27-cypripedium/README.md).

| Theorem | Conclusion |
|---|---|
| `cymb_eleven` | $K=11$ forces $t=53$ and either $\alpha=2$ or $4\mid\alpha$. |
| `cymb_forty_one` | If $t=41$, then $K\ge12$. |
| `cymb_not_two` | If $\alpha\ne2$ and $4\nmid\alpha$, then $K\ge12$ on either support. |

These results allow composite $e$. They leave higher costs open on both supports and two exponent cases at cost eleven on the support containing 53.

## Finite verification

At $K=11$ there are $\binom{15}{4}=1365$ possible vectors of five nonnegative charges on each support. [CymbidiumChecks](CymbidiumChecks.lean) proves by kernel reduction that when $\alpha\ne2$ and $4\nmid\alpha$, every vector fails an initial necessary condition. For the other two cases on 41, [CymbidiumVectors](CymbidiumVectors.lean) first chooses the small outside free leaves among $\{7,31,127\}$ and tests the paid binary keys in five groups of three. The branch corresponding to an actual forest must pass every group. This follows from the common assignment in `cypd_tests` and distributivity of intersection over union.

[check.py](check.py) independently enumerates the vectors and computes the rational comparisons with the earlier Cotinus and Crownvetch tables. The counts below are assignments, including the choice of outside leaves, after the indicated number of keys.

| On support 41 | 0 | 3 | 6 | 9 | 12 | 15 |
|---|---:|---:|---:|---:|---:|---:|
| $\alpha=2$ | 115 | 25 | 16 | 7 | 1 | 0 |
| $4\mid\alpha$ | 96 | 24 | 7 | 2 | 1 | 0 |

For comparison the script also runs the 18-key tests at 53. When $\alpha=2$ it retains 101 assignments over 33 vectors. When $4\mid\alpha$ it retains 43 over 18 vectors. These numerical counts describe remaining possibilities under necessary tests. They do not establish existence of any such $n$.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 3 modules and 12 matching named axiom reports. The [kernel replay](kernel.log) checked all 42 declarations, including 34 theorem declarations with no omitted proofs. The replay excluded one compiler-generated partial recursion helper, `FiveSeedForest.cymbWalk._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md) and [Cypripedium](../2026-12-27-cypripedium/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CypripediumTests and its imports already available, use `PREBUILT=1 bash verify.sh`.
