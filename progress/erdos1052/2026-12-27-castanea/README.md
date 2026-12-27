# The remaining cost-three case excludes 13

Let `FiveNoFive.Data n S` hold with $S=\{11,17,19,t,79\}$ and $t=41$ or $53$. Write $e=\nu_2(n)$, $T$ for `sourceForest n S 2` and $K$ for `oddCost S T`. As in [Caspia](../2026-12-27-caspia/README.md), $K$ counts factors from $S$ with multiplicity in the product of $q+1$ over the ordinary prime forest $T$.

[CastaneaComplete](CastaneaComplete.lean) proves

$$e\ge17,\quad 13\mid n\quad\Longrightarrow\quad K\ge4.$$

More precisely, if $e\ge17$ and $K=3$, then

$$\nu_{17}(n)\equiv4\pmod8,\qquad 41761\in O,\qquad 13\nmid n,$$

where $O$ consists of the odd prime factors of $n$ outside $T$. These conclusions do not require additional hypotheses on the exponents of the repeated primes.

## Divisibility at the repeated primes

Write $\alpha_s=\nu_s(n)$ for $s\in S$. Starting at $2\mid\alpha_s$, the [lifting lemma](CastaneaLift.lean) upgrades $a\mid\alpha_s$ to $2a\mid\alpha_s$ if some divisor of $s^a+1$ cannot divide $s^{\alpha_s}+1$. Indeed, if $\alpha_s/a$ were odd, the smaller shift would divide the larger one.

The following table gives the first divisor used for each $a$. Each column applies when its base is in $S$. The asterisk marks the one step requiring a further condition.

| $a$ | 17 | 19 | 41 | 53 | 79 |
|---:|---:|---:|---:|---:|---:|
| 2 | 5 | 181 | 29 | 5 | 3121 |
| 4 | 41761* | 3833 | 137 | 232073 | 1097 |
| 8 | 18913 | 15073 | 234850742033 | 31129845205681 | 97 |
| 16 | 257 | 97 | 31879515457326527173216321 | 136593761 | 1021793 |
| 32 | 1409 | 151681 | 31468795771145892353 | 3283525959862263846587393 | 449 |
| 64 | 769 | 36097 | 120577 | 72577 | 257 |
| 128 | 3329 | 257 | 257 | 257 | 769 |

The proofs for [17, 19 and 79](CastaneaSmall.lean) and [41 and 53](CastaneaLarge.lean) use three obstructions.

* A divisor congruent to 2 modulo 3 and coprime to $2\cdot11\cdot17\cdot19\cdot41\cdot53\cdot79$ would force an ordinary prime with the wrong residue. Sometimes this applies after following several ordinary primes via the shifts $p+1$.
* A forced ordinary prime with $49\mid p+1$ would make 7 a repeated prime.
* Two distinct ordinary primes whose shifts are divisible by 7 would also make 7 a repeated prime.

The [Lucas certificates](CastaneaPrimes.lean) and shift obstructions adapt `FiveNoFivePrimes2`, `FiveNoFiveNewLevels`, `FiveNoFiveLevels1`, `FiveNoFiveStops1`, `FiveNoFiveExtraLevels` and `FiveNoFiveConditional`. The [separate arithmetic check](check.py) verifies the witnesses, the 35 entries and their terminal obstructions. Its [output](independent.log) is included.

## Why 17 is exceptional

The other four possible bases in the table each give $256\mid\alpha_s$ whenever present. For 17 the same conclusion follows from $8\mid\alpha_{17}$. In that event [Caspia](../2026-12-27-caspia/CaspiaComplete.lean) rules out $K=3$.

Otherwise $4\mid\alpha_{17}$ and $8\nmid\alpha_{17}$, so $17^4+1=2\cdot41761$ divides $17^{\alpha_{17}}+1$. The complementary product forces the ordinary prime 41761 into $O$. Since both $41761+1$ and $13+1$ are divisible by 7, the presence of 13 is impossible. Together with [Avena's lower bound](../2026-12-27-avena/AvenaComplete.lean), this proves the stated result. The remaining case without 13 and the general Erdős problem 1052 remain open in this argument.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 25 matching named axiom reports. The [kernel replay](kernel.log) checked all 63 declarations, including 63 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md) and [Caspia](../2026-12-27-caspia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CaspiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
