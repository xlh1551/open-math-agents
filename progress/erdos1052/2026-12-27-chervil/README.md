# Eight tables covering cost four

Assume `FiveNoFive.Data n S` with $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. Write $e=\nu_2(n)$. Let $T$ be the forest starting at the ordinary prime factors of $2^e+1$ and following each prime $q$ to the ordinary factors of $q+1$. An ordinary prime is an odd prime divisor of $n$ outside $S$. Write $O$ for the odd prime divisors of $n$ outside $T$. For $j(s)=\nu_s(\prod_{q\in T}(q+1))$, put

$$K=\sum_{s\in S}j(s),\quad M=\prod_{s\in S}s^{j(s)},\quad m=e+1-j(2).$$

[Castor](../2026-12-27-castor/README.md) gives $K\ge4$ when $e\ge17$. At equality, [chv_complete](ChervilComplete.lean) places $(M,m)$ in an explicit list. Each true flag requires the indicated prime to be in $O$. A false flag leaves membership unspecified.

| Known members of $O$ used in the bound | Pairs for $t=41$ | Pairs for $t=53$ |
|---|---:|---:|
| None | 29 | 33 |
| 31 | 25 | 30 |
| 7 | 13 | 14 |
| 7 and 31 | 8 | 8 |

These are necessary conditions. A pair in a table need not arise from a unitary perfect number. The exclusion of cost four and Erdős problem 1052 remain open.

## The identity and inequalities

Put $P=T\setminus\{3\}$ and $R=\prod_{q\in P}q/(q+1)$. The [forest balance](../2026-12-27-cardinal/CardinalBalance.lean) gives $2^{j(2)}M\prod_{q\in T}q/(q+1)=2^e+1$. Since $3\in T$, the product over $T$ is $3R/4$. Using $j(2)+m=e+1$ gives [chv_identity](ChervilIdentity.lean),

$$3MR\,2^e=2\cdot 2^m(2^e+1).$$

Let $W$ be the [lower bound from Centaurea](../2026-12-27-centaurea/CentaureaComplete.lean) for the chosen flags and multiplicities. Substituting $W\le R\le1$ and $2^{-e}\le2^{-17}$ gives [two tests](ChervilPrice.lean) at any cost when $e\ge17$,

$$2\cdot 2^m<3M,\qquad 3MW\,2^{17}\le 2\cdot 2^m(2^{17}+1).$$

The first inequality is strict because $2^e+1>2^e$. It holds without a lower bound on $e$. At $K=4$, combining it with $M\le79^4$ yields **$m\le25$**. Also $M<2^m<2M$ by [Carissa](../2026-12-27-carissa/README.md), so $m=\lfloor\log_2 M\rfloor+1$.

## Coverage and independent checks

[ChervilVectors](ChervilVectors.lean) lists the 70 nonnegative five-tuples summing to four. It proves that the actual multiplicities give a listed vector and that its product and weight give the required values. [chv_lookup](ChervilTable.lean) uses `decide +kernel` to check that every vector passing both tests has its pair in the appropriate table.

[check.py](check.py) instead enumerates unordered prime quadruples with repetition, computes the bounds with exact fractions and compares the results to the literal Lean lists. The [counts](independent.log) total 160 entries across the eight lists, with overlap between flag choices.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 11 matching named axiom reports. The [kernel replay](kernel.log) checked all 42 declarations, including 33 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md) and [Centaurea](../2026-12-27-centaurea/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CentaureaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
