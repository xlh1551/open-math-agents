import MahoniaCount
import MahoniaFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem mhn_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (kr : k+1≤R) (rk : R≤2*k+32)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤22+2*k)
    (clear : p%2^R∉mhnExceptions R k) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have small : p%2^R ∈ range (2^R) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  have outside : p%2^R∉mhnPrefix R k ∪ range (2^(k+17)) :=
    fun h => clear (mem_inter.mpr ⟨h,small⟩)
  obtain ⟨i,lt,hit⟩ := mhn_failure D free pp fac bad kr rk le
    (fun h => outside (mem_union_right _ h))
  exact outside (mem_union_left _ (mhn_prefix_mem (R:=R) (r:=p%2^R) (i:=i) lt hit))

noncomputable def mhnStandard (R : ℕ) :=
  mhnExceptions R ((R-21)/2) ∩ lmnExceptions R

noncomputable def mhnWide (R : ℕ) :=
  mhnExceptions R ((7*R/5-21)/2)

theorem mhn_standard_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) (pos : 1≤R)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤R)
    (clear : p%2^R∉mhnStandard R) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_cases hit : p%2^R∈lmnExceptions R
  · exact mhn_height (k:=(R-21)/2) (R:=R) D free pp fac (by omega) (by omega)
      (by omega) (fun h => clear (mem_inter.mpr ⟨h,hit⟩))
  exact lmn_height D free pp fac le hit

theorem mhn_wide_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) (pos : 1≤R)
    (le : 5*elmDistance (padicValNat 2 n) (2*bayWidth d)≤7*R)
    (clear : p%2^R∉mhnWide R) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  mhn_height (k:=(7*R/5-21)/2) (R:=R) D free pp fac (by omega) (by omega)
    (by omega) clear

#print axioms mhn_height
#print axioms mhn_standard_height
#print axioms mhn_wide_height

end FiveSeedForest
