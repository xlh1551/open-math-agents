import GalanthusValue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ : ℤ}

theorem gal_factor_of_val (h : GalVal k α) : ∃ t : ℤ, α=2^k*(1+2*t) := by
  unfold GalVal at h
  obtain ⟨t,eq⟩ := Int.modEq_iff_add_fac.mp h.symm
  refine ⟨t,?_⟩
  rw [eq,pow_succ];ring

theorem gal_factor (t : ℤ) (k : ℕ) : GalVal k (2^k*(1+2*t)) := by
  unfold GalVal
  apply Int.ModEq.symm
  apply Int.modEq_iff_add_fac.mpr
  exact ⟨t,by rw [pow_succ];ring⟩

theorem gal_mul (h : GalVal k α) (g : GalVal l β) : GalVal (k+l) (α*β) := by
  obtain ⟨s,hs⟩ := gal_factor_of_val h
  obtain ⟨t,ht⟩ := gal_factor_of_val g
  rw [show α*β=2^(k+l)*(1+2*(s+t+2*s*t)) by rw [hs,ht,pow_add];ring]
  exact gal_factor _ _

theorem gal_neg (h : GalVal k α) : GalVal k (-α) := by
  obtain ⟨t,eq⟩ := gal_factor_of_val h
  rw [show -α=2^k*(1+2*(-t-1)) by rw [eq];ring]
  exact gal_factor _ _

theorem gal_add_of_lt (h : GalVal k α) (g : GalVal l β) (lt : k<l) :
    GalVal k (α+β) := by
  unfold GalVal at h ⊢
  simpa only [add_zero] using h.add (gal_zero g lt)

theorem gal_add (h : GalVal k α) (g : GalVal l β) (ne : k≠l) :
    GalVal (min k l) (α+β) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [min_eq_left lt.le];exact gal_add_of_lt h g lt
  rw [min_eq_right lt.le,add_comm];exact gal_add_of_lt g h lt

theorem gal_sub (h : GalVal k α) (g : GalVal l β) (ne : k≠l) :
    GalVal (min k l) (α-β) := by rw [sub_eq_add_neg];exact gal_add h (gal_neg g) ne

#print axioms gal_factor_of_val
#print axioms gal_factor
#print axioms gal_mul
#print axioms gal_neg
#print axioms gal_add_of_lt
#print axioms gal_add
#print axioms gal_sub

end FiveSeedForest
