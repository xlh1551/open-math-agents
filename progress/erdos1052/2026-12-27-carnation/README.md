# Divisibility of the exponent of 11 at cost three

Let `FiveNoFive.Data n S` hold with S = {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Write $e=\nu_2(n)$. The ordinary binary forest T starts with the ordinary prime factors of $2^e+1$ and follows ordinary prime divisors of q+1 from each q. Ordinary primes are odd prime factors of n outside S. Write j(s) for the multiplicity of s in the product of q+1 over T, and $K=\sum_{s\in S}j(s)$.

[ctn_complete](CarnationComplete.lean) proves

$$e\ge17,\quad K=3,\quad 256\mid\nu_s(n)\text{ for every }s\in S\setminus\{11\}\qquad\Longrightarrow\qquad 4\mid\nu_{11}(n).$$

This rules out the residue 2 modulo 4 for the exponent of 11 under the stated assumptions. The case of an exponent divisible by 4 and the general Erdős problem 1052 remain open in this argument.

## Two forced sets

Use [Cardinal](../2026-12-27-cardinal/README.md) notation. O consists of the odd prime factors of n outside T. Write $x_p=p^{\nu_p(n)}$, $x=x_{11}$, $M=\prod_{s\in S}s^{j(s)}$ and $m=e+1-j(2)$. We have

$$M\prod_{p\in O}(x_p+1)=2^m\prod_{p\in O}x_p.$$

Suppose 4 does not divide the exponent of 11. This exponent is even, so x is an odd power of 121. In particular 61 divides x+1. [The complementary equation](CarnationOutside.lean) forces 61 into O, and then 31 since 61+1 = 2·31. Both are ordinary. We can remove these entries along with 11 before choosing the smallest remaining term. The [eight large entries](../2026-12-27-carlina/CarlinaMany.lean) all avoid 11, so this remains valid for arbitrarily large x.

The [prefix lemma](CarnationPrefix.lean) uses the following two choices. Here v counts powers of two in the removed shifts, and w is a lower bound on any remaining entry below $2^{50}$.

| Case | Removed indices J | v | w |
|---|---|---:|---:|
| 7 outside O | 11, 31, 61 | 7 | 31 |
| 7 in O | 7, 11, 31, 61 | 10 | 7 |

Every remaining small entry is an ordinary prime congruent to 1 modulo 6. When 7 is absent, 13 would force 7 via 13+1, 19 belongs to S, and 25 is composite. This proves the stronger lower bound in the first row.

## Checking the intervals

For the chosen J, write

$$A=M\prod_{p\in J}(x_p+1)=r(x+1),\qquad B=2^m\prod_{p\in J}x_p=sx.$$

[Carlina](../2026-12-27-carlina/README.md) gives 31 possible pairs (M,m) for each S. In each row of the table, either x = 121 or $x\ge11^6$. Thus we can bound $A/B$ between two rational numbers L and U. For x = 121 both equal $122r/(121s)$. For larger x use

$$L=r/s,\qquad U=\frac{r(11^6+1)}{s\cdot11^6}.$$

The eight large entries force $m\ge v+8$, and the remaining product gives $A<B$. Put $k=m-v-8$ and $G=1-U-19/(2^{50}+1)$. If $L<1$ and $G>0$, the [next entry inequalities](CarnationEstimate.lean) force an integer u satisfying

$$u\ge\max\{w,\lceil L/(1-L)\rceil\},\qquad G(u+1)\le k.$$

[The Lean table](CarnationTable.lean) checks the integer inequalities with `decide`. For each case that meets the budget, either L is at least one or G is positive and the minimum bound is incompatible with the upper bound. This proof uses no external search results.

The [independent check](check.py) uses exact fractions and [records](independent.log) the following counts across both supports, the two choices of J and the two ranges of x.

| Reason for exclusion | Cases |
|---|---:|
| Insufficient powers of two | 178 |
| Lower ratio at least one | 8 |
| Incompatible bounds on the next entry | 62 |
| Total | 248 |

## Connection to the earlier local development

A separate Lean check with the original imports and the earlier `FiveNoFiveAllSuppliers` module gave the stronger conclusion $2048\mid\nu_{11}(n)$ under the same hypotheses.

```lean
import CarnationComplete
import FiveNoFiveAllSuppliers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem ctn_local_high {n : ℕ} {S : Finset ℕ} (D : FiveNoFive.Data n S)
    (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    2048 ∣ n.factorization 11 :=
  FiveNoFive.high_eleven_of_four D (ctn_complete D large cost high)

#print axioms ctn_local_high
end FiveSeedForest
```

The additional module belongs to the older local development. The standalone verification below covers the divisibility by 4 and the five modules in this package. It omits that separate import and its dependencies.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 8 matching named axiom reports. The [kernel replay](kernel.log) checked all 25 declarations, including 22 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md) and [Carlina](../2026-12-27-carlina/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CarlinaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
