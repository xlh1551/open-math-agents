# Seven remaining terminal assignments at cost eleven

Under `FiveNoFive.Data n S` with $e=\nu_2(n)\ge17$ and binary odd cost $K=11$, let $T$ be the binary forest. Let $V$ be its paid terminals with $q+1\le32768$. Write $h$ for the charges of $T$ and $g$ for the charges of $T\setminus V$, in the order $(11,17,19,53,79)$.

[Drosera](../2026-12-27-drosera/README.md) gives twelve possible pairs $(h,V)$ and proves that $g$ has sum at most one. Only the entries at 19 and 53 can be positive.

## Longer multiplier checks

The two sets of exhausted primes used here are $\{11,17,53,79\}$ and $\{11,17,19,79\}$. At least one applies to every row. When all charges in $g$ vanish, both tests apply.

For a nonterminal $r$ with least ordinary child $q$, write $r+1=qk$. None of the exhausted primes divides $k$. [DryasTable](DryasTable.lean) supplies 22 and 26 coefficient replacements for the two cases. Each coefficient is at least $2/1600$ and at most the original coefficient. [DryasEdge](DryasEdge.lean) checks $1+C(qk-1)\le kC(q)$ through the larger range $k<1600$ when the coefficient at $q$ changes. The lower bound on $C(q)$ handles all larger multipliers.

[DryasWeight](DryasWeight.lean) gives the resulting binary product bound. [DryasTests](DryasTests.lean) applies it to $V$ and to the free terminals, with the same estimate for larger paid terminals as in [Dipsacus](../2026-12-27-dipsacus/README.md).

## Remaining cases

[DryasComplete](DryasComplete.lean) proves membership of the actual data in this shorter table.

| Exponent at 11 | Pairs before | Pairs after | Projections onto the original flags | Possible $h$ |
|---|---:|---:|---:|---|
| $\alpha=2$ | 10 | 6 | 5 | $(0,3,3,3,2)$ or $(1,4,3,1,2)$ |
| $4\mid\alpha$ | 2 | 1 | 1 | $(1,4,3,1,2)$ |

Now $g_{53}=0$ as well. The only remaining contribution possible across all shifts outside $V$ is a single factor of 19. The [independent enumeration](independent.log) shows that five assignments use every charge and two leave one 19. [check.py](check.py) verifies both rounds of coefficient replacements by trial division and reproduces the comparisons with exact fractions.

These are necessary conditions for cost eleven. This package leaves the existence question open.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 27 matching named axiom reports. The [kernel replay](kernel.log) checked all 60 declarations, including 41 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md), [Diphylleia](../2026-12-27-diphylleia/README.md), [Dipsacus](../2026-12-27-dipsacus/README.md) and [Drosera](../2026-12-27-drosera/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With DroseraComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
