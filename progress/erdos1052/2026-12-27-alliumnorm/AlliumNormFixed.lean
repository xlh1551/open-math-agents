import AlchemillaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H J K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y : ℕ} {z : ℕ×ℕ}

-- Fix one period for all the cutoffs. No prime in this period divides a norm.
theorem allm_phase (P : ℕ) (z : ℕ×ℕ) :
    alcNorm P 0 0 z ≡ 1 [MOD 8*P] := by
  have left : alcU P 0 z.1 ≡ 0 [MOD 8*P] := by
    unfold alcU
    rw [zero_add,←mul_assoc]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have right : alcV P 0 z.2 ≡ 1 [MOD 8*P] := by
    unfold alcV
    rw [zero_add,←mul_assoc]
    exact Nat.modulus_mul_add_modEq_iff.mpr (Nat.ModEq.refl _)
  rw [alc_identity]
  simpa using ((left.pow 2).add (left.mul right)).add (right.pow 2)

theorem allm_avoid (pp : p.Prime) (dv : p∣8*P) (z : ℕ×ℕ) :
    ¬p∣alcNorm P 0 0 z :=
  ags_safe (by decide : 0<1) pp.one_lt ((allm_phase P z).of_dvd dv)

theorem allm_cover (period : ∀ p : ℕ, p.Prime → p≤x → p∣8*P) (J : ℕ) :
    (Icc 1 J) ×ˢ (Icc 1 J) ⊆ (alcPairs P 0 0 J ∪ alcBig P 0 0 J) ∪
      (alcMid P x J).biUnion (alcBad P 0 0 J) := by
  intro z hz
  by_cases co : Nat.Coprime (alcU P 0 z.1) (alcV P 0 z.2)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,co⟩))
  obtain ⟨p,pp,du,dv⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
  have bad : p∣alcNorm P 0 0 z := by
    rw [alc_identity]
    exact dvd_add (dvd_add (dvd_pow du (by decide)) (dvd_mul_of_dvd_left du _))
      (dvd_pow dv (by decide))
  have nd : ¬p∣8*P := fun h => allm_avoid pp h z bad
  have gt : x<p := lt_of_not_ge fun le => nd (period p pp le)
  rcases lt_or_ge J p with big|small
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hz,p,pp,big,nd,du,dv⟩))
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,small⟩,pp,nd⟩,mem_filter.mpr ⟨hz,du,dv⟩⟩)

theorem allm_losses (pos : 0<P) (period : ∀ p : ℕ, p.Prime → p≤x → p∣8*P)
    (side : 8*P≤J) : x*J^2≤x*(alcPairs P 0 0 J).card+x*J+4*J^2 := by
  have ub (i : ℕ) (idx : i∈Icc 1 J) : alcU P 0 i≤J^2 := by
    unfold alcU
    rw [zero_add,←mul_assoc,pow_two]
    exact Nat.mul_le_mul side (mem_Icc.mp idx).2
  have first := alc_large (Y:=0) pos ub
  have total := (card_le_card (allm_cover period J)).trans (card_union_le _ _)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,←pow_two] at total
  have pair := card_union_le (alcPairs P 0 0 J) (alcBig P 0 0 J)
  have le := Nat.mul_le_mul_left x (total.trans (Nat.add_le_add_right
    (pair.trans (Nat.add_le_add_left first _)) _))
  rw [mul_add,mul_add] at le
  exact le.trans (Nat.add_le_add_left (alc_medium P 0 0 x J) _)

theorem allm_many (pos : 0<P) (large : 16≤x)
    (period : ∀ p : ℕ, p.Prime → p≤x → p∣8*P) (side : 8*P≤J) :
    J^2≤2*(alcPairs P 0 0 J).card := by
  have loss := allm_losses pos period side
  have a := Nat.mul_le_mul_right (J^2) large
  have b := Nat.mul_le_mul_left x (show 4*J≤J^2 by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega))
  rw [show x*(4*J)=4*(x*J) by ring] at b
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<x)
  rw [show x*(2*(alcPairs P 0 0 J).card)=2*(x*(alcPairs P 0 0 J).card) by ring]
  omega

#print axioms allm_phase
#print axioms allm_avoid
#print axioms allm_cover
#print axioms allm_losses
#print axioms allm_many

end FiveSeedForest
