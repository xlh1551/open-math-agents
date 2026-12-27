# Binary charge is at least eleven

The theorem `FiveSeedForest.cym_complete` in [CyclamenComplete](CyclamenComplete.lean) raises the [Crownvetch](../2026-12-27-crownvetch/README.md) lower bound from ten to eleven. Assume `D : FiveNoFive.Data n S` and $e=\nu_2(n)\ge17$. In these restricted cases of Erdős 1052, $n$ is unitary perfect, $5\nmid n$, and the repeated odd prime factors are $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. The theorem allows composite $e$.

Let $T$ be the binary forest. Start with ordinary prime factors of $2^e+1$ and follow ordinary prime factors of each shift $q+1$. Here ordinary primes are odd prime factors of $n$ outside $S$. The bound counts labels with multiplicity.

$$h_s=\sum_{q\in T}\nu_s(q+1),\qquad K=\sum_{s\in S}h_s\ge11.$$

Both supports remain open at higher cost.

## From a forest to a finite search

Suppose $K=10$. [Cryptanthus](../2026-12-27-cryptanthus/README.md) gives necessary inequalities for one choice of the small outside free leaves $C$ and the set $X$ of keys of paid binary primes. The keys allow several possible primes to be treated together when the exponent of 11 is two. The comparisons are valid for every finite set $F$ containing $37,43,67$ and its selection $E=X\cap F$.

[The finite search](CyclamenVectors.lean) starts with the eight possible selections from $\{37,43,67\}$. For $t=53$ the search then adds five blocks of three keys each. At a new block $P$, it tries all subsets of $P$ and discards any choice that fails the comparisons. The actual forest always supplies the subset $X\cap P$, since

$$X\cap(F\cup P)=(X\cap F)\cup(X\cap P).$$

The lemma `cym_walk` proves this coverage by induction. It suffices to check that no branch ends outside two specified exceptions. [CyclamenChecks](CyclamenChecks.lean) proves that assertion by kernel reduction over the 1001 five-component vectors of sum ten on each support, with three possible pairs of exponent flags. The larger computations are split into five lists by the first two components, with a proof that their union covers every vector.

## Two exceptions at 53

Both require $\nu_{11}(n)=2$. The coordinates below are ordered as $11,17,19,53,79$. Write $M=\prod_{s\in S}s^{h_s}$, $m=\lfloor\log_2M\rfloor+1$ and $r=2^{m+1}/(3M)$. [CyclamenResidual](CyclamenResidual.lean) sharpens the lower bound for the binary product in each row until it strictly exceeds $r(1+2^{-30})$.

| Charge vector | Selected keys among the 18 tested | $m$ | Excess in millionths, rounded |
|---|---|---:|---:|
| $(1,3,2,1,3)$ | 37, 67, 157, 271, 373, 607, 631, 1087 | 49 | 1224.949201 |
| $(0,2,3,1,4)$ | 37, 67, 157, 151, 271, 607, 631 | 52 | 0.618537 |

**First row.** The shifts of 67, 271 and 1087 already consume all three occurrences of 17. An actual prime 373 would require a fourth. Therefore 373 represents a different prime, whose $Y$ factor is at least $999/1000$.

**Second row.** The remaining budget allows one occurrence of 53 and two of 79. A further shift divisible by 53 has $Y\ge999550/10^6$. All other remaining paid shifts have prime factors only in $\{2,79\}$ and contain 79. Up to $2^{18}$ a sieve leaves just 10111 and 49927 as possible additional primes. Their shifts together need three occurrences of 79. Thus at most one further prime in this group has a shift up to $2^{18}$, with $Y\ge999898/10^6$. Larger shifts have $Y\ge999992/10^6$. The product of these three bounds is valid even when some groups are empty, since every factor is at most one.

## Verification

[check.py](check.py) independently enumerates all compositions and uses rational arithmetic with the tables from Cotinus and Crownvetch. On support 41 only two assignments reach the first block, and neither passes. On 53 the counts starting just before the first block are **278, 61, 50, 29, 14, 3, 2** in the low case and **167, 39, 34, 15, 2, 1, 0** in the high case. Neither middle case reaches a block. All inequalities, including both final gaps, are checked exactly.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 32 matching named axiom reports. The [kernel replay](kernel.log) checked all 89 declarations, including 72 theorem declarations with no omitted proofs. The replay excluded one compiler-generated partial recursion helper, `FiveSeedForest.cymWalk._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md) and [Cryptanthus](../2026-12-27-cryptanthus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CryptanthusTests and its imports already available, use `PREBUILT=1 bash verify.sh`.
