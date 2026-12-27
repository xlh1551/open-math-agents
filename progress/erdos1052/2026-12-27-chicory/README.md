# Reserving large prime powers at cost four

Assume `FiveNoFive.Data n S` and $K=4$ with $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. Use [Chervil's notation](../2026-12-27-chervil/README.md) for $K$, $m$ and the odd prime factors $O$ outside the binary forest. Call $x_p=p^{\nu_p(n)}$ large if $x_p\ge 2^{50}$. Define two exceptions.

* The exception at 11 occurs if $4\nmid\nu_{11}(n)$.
* The exception at 17 occurs if $8\nmid\nu_{17}(n)$.

Let $J$ consist of indices with small powers and include each exceptional base whose power is small. [chc_complete](ChicoryComplete.lean) proves that every remaining small power in $O\setminus J$ belongs to a prime outside $S$. It also gives the following lower bounds without a lower bound on $\nu_2(n)$.

| Exceptions | Guaranteed large powers in $O\setminus J$ |
|---|---:|
| Neither | 10 |
| Only 11 | 8 |
| Only 17 | 8 |
| Both | 6 |

## Counting the large powers

[Chervil](../2026-12-27-chervil/ChervilPrice.lean) bounds $m$ by 25. Since $S\subseteq O$ and $|O|\le m$, at most 20 primes belong to $O\setminus S$. For each nonexceptional $s\in S$ we have $256\mid\nu_s(n)$ and $x_s\ge 2^{1025}$. For $s\ge17$ this follows using $17^{256}>2^{1025}$. At 11 we use [Carnelian](../2026-12-27-carnelian/CarnelianBridge.lean) to get $512\mid\nu_{11}(n)$.

Put $L=\{p\in O:p\mid x_s+1\}$. By [Carissa](../2026-12-27-carissa/CarissaOrder.lean) the divisibility by 256 prevents every member of $S$ from belonging to $L$. If all $x_p$ with $p\in L$ were small, the [divisibility bound](ChicoryRoot.lean) would imply

$$2^{1025}<x_s+1\le 2^m\prod_{p\in L}x_p\le 2^{25}(2^{50})^{20}=2^{1025}.$$

Thus $s$ and a prime outside $S$ both give large powers. [Distinct bases](ChicoryMany.lean) require distinct witnesses outside $S$. Removing $J$ preserves all these powers.

## Small entries

The [exception lemmas](ChicoryChain.lean) give four possible small powers at 11, with exponents $2,6,10,14$, and two at 17, with exponents $4,12$. The exception at 17 forces $41761,157,7\in O$ and $13\nmid n$. The [exception at 11](../2026-12-27-carnation/CarnationOutside.lean) forces $61,31\in O$.

For a remaining ordinary prime other than 7, [chc_floor](ChicoryComplete.lean) gives $x_p>7$. This improves to $x_p>30$ if 7 is absent from $O$ or if the exception at 17 occurs. These bounds provide starting conditions for a search. They leave cost four and Erdős problem 1052 open.

[check.py](check.py) independently verifies the numerical comparisons, exponent cutoffs, shift factors and counts for both supports. See the [recorded output](independent.log).

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 4 modules and 13 matching named axiom reports. The [kernel replay](kernel.log) checked all 29 declarations, including 27 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md) and [Chervil](../2026-12-27-chervil/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ChervilComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
