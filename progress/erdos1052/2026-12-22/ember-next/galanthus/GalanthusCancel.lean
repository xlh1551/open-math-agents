import GalanthusArithmetic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ : ℤ}

theorem gal_exists (ha : α≠0) : ∃ k, GalVal k α := by
  obtain ⟨k,t,ot,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  have aux : GalVal k (α.natAbs : ℤ) := by
    apply (gal_nat _ k).mpr
    rw [eq]
    exact borage_low (Nat.odd_iff.mp ot)
  rw [Int.natCast_natAbs] at aux
  refine ⟨k,?_⟩
  rcases le_total 0 α with pos|neg
  · rwa [abs_of_nonneg pos] at aux
  rw [abs_of_nonpos neg] at aux
  simpa only [neg_neg] using gal_neg aux

theorem gal_ne (h : GalVal k α) : α≠0 := by
  intro eq
  exact gal_not_zero h (by rw [eq])

theorem gal_cancel (h : GalVal k (α*β)) (g : GalVal l α) :
    l≤k ∧ GalVal (k-l) β := by
  have ne : β≠0 := by
    intro z
    exact gal_ne h (by rw [z,mul_zero])
  obtain ⟨j,hj⟩ := gal_exists ne
  have eq := gal_unique h (gal_mul g hj)
  exact ⟨by omega,by rwa [show k-l=j by omega]⟩

theorem gal_unscale (h : GalVal (l+k) (α*β)) (g : GalVal l α) : GalVal k β := by
  simpa only [Nat.add_sub_cancel_left] using (gal_cancel h g).2

theorem gal_odd_left (g : GalVal 0 α) (h : GalVal k (α*β)) : GalVal k β := by
  exact (gal_cancel h g).2

theorem gal_scale (h : GalVal k β) (l : ℕ) : GalVal (l+k) (2^l*β) :=
  gal_mul (gal_pow _) h

theorem gal_scale_unit (h : GalVal 0 β) (l : ℕ) : GalVal l (2^l*β) :=
  gal_scale h l

#print axioms gal_exists
#print axioms gal_ne
#print axioms gal_cancel
#print axioms gal_unscale
#print axioms gal_odd_left
#print axioms gal_scale
#print axioms gal_scale_unit

end FiveSeedForest
