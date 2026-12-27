# Testing a small outside forest

Assume `FiveNoFive.Data n S`, $e=\nu_2(n)\ge17$, and odd cost eleven for the binary forest $T$. [Dryas](../2026-12-27-dryas/README.md) leaves seven possible assignments. We now constrain the ordinary primes outside $T$. Write $M=\prod_{s\in S}s^{h_s}$ and $m=\lfloor\log_2 M\rfloor+1$ for the charge vector $h$.

Let $P$ be the ordinary outside primes at least 58,000. In the case $\nu_{11}(n)=2$ remove the pair 31 and 61 from the smaller outside primes and set $b=1$. Otherwise set $b=0$. Write $X$ for the remaining small outside primes, and define

$$r=\prod_{p\in X}\frac p{p+1},\qquad
U=\frac M{2^m}\left(\frac{122\cdot32\cdot62}{121\cdot31\cdot61}\right)^b,\qquad
d=m-14-6b-\sum_{p\in X}\nu_2(p+1).$$

## A second count of large primes

[EchinopsRatio](EchinopsRatio.lean) accounts for the removed factors and bounds the correction from the high prime powers. [Digitalis](../2026-12-27-digitalis/README.md) forces at least nine primes in $P$. The dyadic budget allows at most $d+9$. Therefore $d\ge0$, $U<r$ and, with $F=58000/58001$,

$$rF^{d+9}\le U(1+2^{-500}).$$

Write $B$ for the positive denominator of the reduced fraction $U/r$. [EchinopsHeight](EchinopsHeight.lean) and [EchinopsComplete](EchinopsComplete.lean) give the stronger implication

$$B(2^{20})^d\le2^{207}\quad\Longrightarrow\quad d\ge1,\qquad rF^{d-1}\left(\frac{2^{20}}{2^{20}+1}\right)^{10}\le U(1+2^{-500}).$$

Indeed, if at most nine primes in $P$ exceeded $2^{20}$, we could remove at most $d$ primes of size at most $2^{20}$ to leave at most nine. After this removal the product of the high repeated prime powers would be at most $(16\cdot2^{207})^{512}=2^{108032}$, below its proved lower bound. Thus at least ten primes exceed the second cutoff.

## Safe pruning

[EchinopsSuffix](EchinopsSuffix.lean) proves a lower bound for any completion of a partially selected set. For a remaining budget $j$, an empty list has bound $F^j$. At each candidate $p$ of cost $c$ take the lesser of the bound for skipping it and, if $c\le j$, the bound for the remaining list at $j-c$ multiplied by $p/(p+1)$. The theorem `ecp_prune` justifies dropping a branch when either the strict lower test or this optimistic upper test fails.

## What the numerical search establishes

[check.py](check.py) reconstructs the seven rows with exact fractions and tests candidate sets using trial division and a separate search with bit sets for available children. In [independent.log](independent.log), 16,718 states reach 781 viable leaves before the stronger denominator test. The largest adjusted denominator has 200 bits. No leaf survives.

The Lean proofs here establish the numerical conditions and the pruning bound. Ruling out cost eleven also requires a proof of catalogue coverage, a sound search and a verified evaluation of the search on every row.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 13 matching named axiom reports. The [kernel replay](kernel.log) checked all 53 declarations, including 46 theorem declarations with no omitted proofs. The replay excluded one compiler-generated partial recursion helper, `FiveSeedForest.ecpSuffix._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md), [Deutzia](../2026-12-27-deutzia/README.md), [Digitalis](../2026-12-27-digitalis/README.md), [Cytisus](../2026-12-27-cytisus/README.md), [Diascia](../2026-12-27-diascia/README.md), [Dimorphotheca](../2026-12-27-dimorphotheca/README.md), [Diphylleia](../2026-12-27-diphylleia/README.md), [Dipsacus](../2026-12-27-dipsacus/README.md), [Drosera](../2026-12-27-drosera/README.md) and [Dryas](../2026-12-27-dryas/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With DryasComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
