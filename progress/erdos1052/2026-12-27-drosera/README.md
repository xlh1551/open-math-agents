# Twelve assignments with at most one unit of odd cost left

Suppose `FiveNoFive.Data n S`, $e=\nu_2(n)\ge17$ and the binary forest $T$ has odd cost eleven. Write $V$ for the paid binary terminals with $q+1\le32768$ and $h_s=\sum_{q\in T}\nu_s(q+1)$. The support in order is $(11,17,19,53,79)$. Among the 31 possibilities in [Dipsacus](../2026-12-27-dipsacus/README.md), each has $g_{11}=0$ and either $g_{17}=0$ or $g_{19}=0$, where $g_s$ is the charge of $T\setminus V$.

## Why exhausted primes constrain a binary edge

If $g_s=0$ then $s\nmid r+1$ for every $r\in T\setminus V$. In particular let $r$ be a nonterminal and $q$ its least ordinary child. In $r+1=qk$ the multiplier $k$ is free of every such $s$. We use this fact for each applicable subset among

$$\{11,17\},\quad\{11,19\},\quad\{11,17,19\},\quad S.$$

[DroseraTable](DroseraTable.lean) lists 71 changes to the original coefficients across these four sets. For a changed coefficient $C(q)$, [DroseraEdge](DroseraEdge.lean) verifies

$$1+C(qk-1)\le kC(q).$$

For $k\ge500$ this follows from $C(q)\ge 2/500$ and $C(qk-1)\le1$. Below 500 the calculation uses $k\equiv2\pmod6$, $5\nmid k$, the exhausted primes, primality of $qk-1$ and the restrictions on other ordinary children. At an unchanged child, lowering the parent's coefficient preserves the original bound.

[DroseraWeight](DroseraWeight.lean) propagates this local inequality through the forest. [DroseraTests](DroseraTests.lean) applies the modified $Y(q)=(q-C(q))/(q+1)$ to the free terminals as well as to $V$. The bound above 32,768 from Dipsacus still applies.

## What remains

[DroseraComplete](DroseraComplete.lean) proves that every actual assignment appears in the following table of possibilities. Each charge vector may have multiple terminal sets.

| Exponent at 11 | Pairs $(h,V)$ | Projections onto the 18 flags | Possible $h$ |
|---|---:|---:|---|
| $\alpha=2$ | 10 | 6 | $(0,3,3,3,2)$ or $(1,4,3,1,2)$ |
| $4\mid\alpha$ | 2 | 2 | $(0,5,3,2,1)$ or $(1,4,3,1,2)$ |

The remainder $T\setminus V$ has odd cost at most one. Its charges at 11, 17 and 79 vanish, so only one further factor of 19 or 53 is possible across all its shifts. Every listed $V$ contains 3391 or 13567.

[check.py](check.py) independently checks admissible multipliers using trial division and recalculates all stages using exact rational arithmetic. [independent.log](independent.log) lists the twelve possibilities and their remaining charges. None of the surviving assignments has been shown realizable. The cost-eleven case remains open.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 27 matching named axiom reports. The [kernel replay](kernel.log) checked all 61 declarations, including 42 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md), [Diphylleia](../2026-12-27-diphylleia/README.md) and [Dipsacus](../2026-12-27-dipsacus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With DipsacusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
