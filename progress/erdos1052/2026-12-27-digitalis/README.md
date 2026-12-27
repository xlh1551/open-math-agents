# At least nine large ordinary primes on the support containing 53

Assume `FiveNoFive.Data n S`, $S=\{11,17,19,53,79\}$, $e=\nu_2(n)\ge17$, and $\alpha=\nu_{11}(n)$ either two or divisible by four. As in [Deutzia](../2026-12-27-deutzia/README.md), let $T$ be the binary forest, $m=e+1-\sum_{q\in T}\nu_2(q+1)$ and $H$ the set $S$ with 11 removed if $\alpha=2$. Let $P$ consist of all ordinary primes of $n$ outside $T$ that are at least 58,000.

**Result.** If $m\le62$, then $|P|\ge9$ (`dgt_nine`). Removing a choice of four or five large roots leaves at least five or four further primes respectively. This applies at any odd cost under the stated hypotheses.

## Bounding the product by counting ordinary primes

Set $x_p=p^{\nu_p(n)}$, $U=H\cup P$ and $d\ge |U|$. The exact reduced product has the form
$$A\prod_{p\in U}(x_p+1)=B\prod_{p\in U}x_p,\qquad B>0.$$

[DigitalisBound](DigitalisBound.lean) proves
$$\prod_{p\in P}x_p\le(dB)^{2^{|P|}-1},\qquad
  \prod_{s\in H}x_s\le(dB)^{2^{|P|}}.$$

For the first inequality repeatedly remove a least remaining power. If it is ordinary, the minimum-factor estimate bounds it by $dB$ and the new coefficient is $Bx_p$. If it belongs to $H$, then $x_p+1$ is coprime to all remaining powers. The repeated primes are excluded by the earlier shift restrictions. An ordinary prime at least $x_p$ cannot divide the even number $x_p+1$, since every odd prime divisor is at most $(x_p+1)/2$. Consequently $x_p+1$ divides $B$, and the new coefficient $Bx_p/(x_p+1)$ is at most $B$. Only ordinary removals increase the exponent in the estimate. For the second inequality, the product of the shifts on $H$ is coprime to the product of the powers on $H$, so it divides $B\prod_{p\in P}x_p$.

## Two successive improvements

[DigitalisLevels](DigitalisLevels.lean) lifts the exponents of 19 and 53 to multiples of 8192, and that of 79 to a multiple of 4096. Together with the bounds at 17 and 11 these imply the lower bounds in the table. Even with $B\le2^{610}$ from Deutzia, $|P|\le7$ would give an upper bound at most $(16\cdot2^{610})^{128}$, which is too small. Thus $|P|\ge8$.

Write $V$ for the ordinary outside primes below 58,000 and $v=\sum_{q\in V}\nu_2(q+1)$. The five repeated primes and at least eight large ordinary primes leave $v\le m-13\le49$.

[DigitalisWeight](DigitalisWeight.lean) bounds the product left after cancelling the chosen children of small nonterminals. Assign $256$ per factor of two in a shift, with an additional $256$ per nonterminal. Replacing each $q$ on the left by $\max(256,q)$ ensures that the chosen children absorb these additional factors. For the ten possible terminals with just one factor of two, the corrections $\lceil q/256\rceil$ have product $201149568<2^{30}$. When $\alpha=2$, the forced vertex 31 saves a further factor $2^{32}$ because its cost is five.

[DigitalisDenominator](DigitalisDenominator.lean) cancels both the chosen children and $2^v$. The possible exceptional power of 11 costs at most 121. The resulting bounds contradict $|P|\le8$ in both cases.

| Exponent at 11 | Bound on $B$ | Upper bound for $\prod_{s\in H}x_s$ if $\# P\le8$ | Strict lower bound |
|---|---:|---:|---:|
| $\alpha=2$ | $2^{410}$ | $2^{105984}$ | $2^{108544}$ |
| $4\mid\alpha$ | $2^{442}$ | $2^{114176}$ | $2^{114688}$ |

[DigitalisComplete](DigitalisComplete.lean) uses the fifth or fourth power of the outside multiplier from [Cynara](../2026-12-27-cynara/README.md) when $m\le62$. The test keeps the original multiplier one for larger $m$. This sharpens a necessary condition for the restricted cases of Erdős 1052.

[check.py](check.py) independently checks the divisibilities, numerical constants, and comparisons. The Lean proof also verifies the primality certificates for intermediate primes in the shift chains.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 36 matching named axiom reports. The [kernel replay](kernel.log) checked all 96 declarations, including 91 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md), [Cotinus](../2026-12-27-cotinus/README.md), [Crownvetch](../2026-12-27-crownvetch/README.md), [Cryptanthus](../2026-12-27-cryptanthus/README.md), [Cyclamen](../2026-12-27-cyclamen/README.md), [Cypripedium](../2026-12-27-cypripedium/README.md), [Cymbidium](../2026-12-27-cymbidium/README.md), [Cynara](../2026-12-27-cynara/README.md) and [Deutzia](../2026-12-27-deutzia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With DeutziaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
