# Excluding cost three under a divisibility hypothesis

[CaspiaComplete](CaspiaComplete.lean) proves $K\ge4$ in the following setting. Let `FiveNoFive.Data n S` hold for $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. Assume

$$e=\nu_2(n)\ge17,\qquad 256\mid\nu_s(n)\quad\text{for each }s\in S\setminus\{11\}.$$

Write $T$ for `sourceForest n S 2`, the forest of ordinary prime factors starting at $2^e+1$ and following factors of $q+1$. Ordinary primes are the odd prime factors of $n$ outside $S$. The cost $K$ counts factors from $S$ with multiplicity in $\prod_{q\in T}(q+1)$.

[Avena](../2026-12-27-avena/README.md) already gives $K\ge3$. At equality, [Carlina](../2026-12-27-carlina/CarlinaTable.lean) gives 31 starting pairs for each support. [CaspiaChecks](CaspiaChecks.lean) checks both lists in Lean using `decide +kernel`. The key step is showing why the checker could never succeed on a genuine solution.

## What the checker rules out

Use [Carnelian](../2026-12-27-carnelian/README.md) notation. The odd prime factors outside $T$ form $O$, with $x_p=p^{\nu_p(n)}$. A starting pair $(M,m)$ gives

$$M\prod_{p\in O}(x_p+1)=2^m\prod_{p\in O}x_p,\qquad 11\le m\le19.$$

At least ten powers are at least $2^{50}$. Every smaller power is an ordinary prime congruent to 1 modulo 6. A state records the previously chosen small primes $J$, the last choice $r$ (initially 1), and

$$A=M\prod_{p\in J}(p+1),\quad B=2^m\prod_{p\in J}p,\quad d=m-v,\quad 2^v\mid\prod_{p\in J}(p+1).$$

The [prefix theorem](../2026-12-27-carnelian/CarnelianComplete.lean) forces $A<B$ and $d\ge10$. Write $Q=2^{50}+1$ and $g=(B-A)Q-19B$. The checker returns false if $g\le0$ on such a state. It also returns false when its recursion depth is exhausted. Both cases leave an unresolved branch.

When $g>0$, the minimum remaining power is a small prime $q>r$. Its shift $y=q+1$ satisfies

$$\max\left(r+1,\left\lfloor\frac{B-1}{B-A}\right\rfloor\right)<y\le
\min\left(2^{50},\left\lfloor\frac{(d-10)BQ}{g}\right\rfloor\right).$$

## Why every genuine continuation is included

1. The shift divides $2^m(\prod_{s\in S}x_s)\prod_{p\in J}p$. [Peel off the support powers](CaspiaFactors.lean). The remaining even divisor is a positive power of two times a subset product of earlier ordinary primes.
2. [Generate every such shift](CaspiaSmooth.lean) up to the upper bound. Each exponent of a support prime is at most 50. The same earlier prime may be used again in a later shift. This relaxation enlarges the set checked. [CaspiaOptions](CaspiaOptions.lean) proves coverage.
3. Keep $q\equiv1\pmod6$ outside $\{19,79\}$. The [trial division test](CaspiaSieve.lean) rejects only composites. It allows a prime equal to a trial divisor.
4. For $2^i\mid y$ with $i>0$ as above, the new shift product is divisible by $2^{v+i}$. Applying the prefix theorem after adjoining $q$ shows $i\le d-10$. The [step lemma](CaspiaStep.lean) therefore includes the child with $A'=Ay$, $B'=Bq$ and $d'=d-i$.

[CaspiaSound](CaspiaSound.lean) proves by induction on the remaining depth that a real prefix cannot pass. For a genuine solution the empty prefix would have to fail for every depth. Both starting tables pass at depth ten, which contradicts $K=3$.

## Independent calculation

[check.py](check.py) reconstructs the two tables from triples of support primes. It recomputes the products and the exact powers of two from each prefix. The [results](independent.log) count generated shifts before the lower bound and prime tests.

| $t$ | Starting pairs | Prefixes | Shifts | Unresolved |
|---:|---:|---:|---:|---:|
| 41 | 31 | 509 | 15,453 | 0 |
| 53 | 31 | 177 | 2,291 | 0 |

Lean uses its own definitions and proofs throughout. The Python results are a cross-check. The theorem leaves larger costs and the general Erdős problem 1052 open.

## Separate check with the older level results

With the original imports, the following additional check gave the same lower bound assuming $13\mid n$ in place of the divisibility condition on the four exponents. It uses the earlier local library, beyond the eight modules of this release. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import CaspiaComplete
import FiveNoFiveAllSuppliers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest
open FiveNoFive

-- Adapt the five cases of FiveNoFiveSourceResidues.strong_repeated.
theorem csp_local_thirteen {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (h13 : 13 ∣ n) :
    4 ≤ oddCost S (sourceForest n S 2) := by
  apply csp_complete D large
  intro p mem
  obtain ⟨ne, pm⟩ := mem_erase.mp mem
  have cases : p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 := by
    rcases D.shape with h|h <;> rw [h] at pm <;>
      simp only [mem_insert, mem_singleton] at pm <;> tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact dvd_trans (by decide : 256 ∣ 512) (exp17_512 D h13 pm)
  · exact dvd_trans (by decide : 256 ∣ 8192) (raisedExp19 D pm)
  · exact dvd_trans (by decide : 256 ∣ 8192) (raisedExp41 D pm)
  · exact dvd_trans (by decide : 256 ∣ 8192) (raisedExp53 D pm)
  · exact dvd_trans (by decide : 256 ∣ 4096) (raisedExp79 D pm)

#print axioms csp_local_thirteen
end FiveSeedForest
```

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 8 modules and 16 matching named axiom reports. The [kernel replay](kernel.log) checked all 75 declarations, including 54 theorem declarations with no omitted proofs. The replay excluded these compiler-generated partial recursion helpers, `FiveSeedForest.cspPowers._unsafe_rec`, `FiveSeedForest.cspSmooth._unsafe_rec`, `FiveSeedForest.cspTree._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md) and [Carnelian](../2026-12-27-carnelian/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CarnelianComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
