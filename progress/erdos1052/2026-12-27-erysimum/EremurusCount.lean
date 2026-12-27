import EmiliaComplete
import ElderberryComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {V W K : Finset ℕ} {f : ℕ → ℕ} {b w : ℕ → ℚ} {L : ℚ}

def ermMiss (W : Finset ℕ) (b : ℕ → ℚ) (x : ℕ) : ℚ :=
  if x ∈ W then 0 else b x

def ermPay (V W : Finset ℕ) (f : ℕ → ℕ) (b : ℕ → ℚ) (x : ℕ) : ℚ :=
  if x ∈ V then ermMiss W b (f x) else 0

theorem erm_nn (V W : Finset ℕ) (f : ℕ → ℕ) (bp : ∀ x, 0 ≤ b x) (x : ℕ) :
    0 ≤ ermPay V W f b x := by
  unfold ermPay ermMiss
  split_ifs <;> first | exact le_rfl | exact bp _

theorem erm_image (V : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → ℚ) (nn : ∀ x, 0 ≤ g x) :
    (∑ y ∈ V.image f, g y) ≤ ∑ x ∈ V, g (f x) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V ne ih =>
    rw [image_insert, sum_insert ne]
    by_cases h : f x ∈ V.image f
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (nn _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

theorem erm_covered (bp : ∀ x, 0 ≤ b x)
    (cover : ∀ x ∈ V, x ∈ W ∨ x ∈ K ∨ x ∈ V.image f) :
    (∑ x ∈ V \ W, b x) ≤ (∑ x ∈ K \ W, b x) + ∑ x ∈ V, ermPay V W f b x := by
  let m := ermMiss W b
  have nn (x : ℕ) : 0 ≤ m x := by
    unfold m ermMiss
    split
    · exact le_rfl
    exact bp _
  have eq (A : Finset ℕ) : (∑ x ∈ A \ W, m x) = ∑ x ∈ A \ W, b x :=
    sum_congr rfl fun _ h => if_neg (mem_sdiff.mp h).2
  have sub : V \ W ⊆ (K \ W) ∪ V.image f := by
    intro x xm
    obtain ⟨xv, xw⟩ := mem_sdiff.mp xm
    rcases (cover x xv).resolve_left xw with xk|hit
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨xk,xw⟩))
    exact mem_union.mpr (Or.inr hit)
  calc
    _ = ∑ x ∈ V \ W, m x := (eq V).symm
    _ ≤ ∑ x ∈ (K \ W) ∪ V.image f, m x :=
      sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x)
    _ ≤ (∑ x ∈ K \ W, m x) + ∑ x ∈ V.image f, m x := by
      rw [←sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun x _ => nn x)
    _ ≤ _ := by
      rw [eq K]
      apply add_le_add le_rfl
      apply (erm_image V f m nn).trans
      exact le_of_eq (sum_congr rfl fun x h => by simp [ermPay, h, m])

theorem erm_count (bp : ∀ x, 0 ≤ b x)
    (cover : ∀ x ∈ V, x ∈ W ∨ x ∈ K ∨ x ∈ V.image f)
    (cap : ∀ x ∈ V, w x ≤ L ∧ w x + b (f x) ≤ b x) :
    (∑ x ∈ V, w x) ≤ ((V ∩ W).card:ℚ)*L +
      ((∑ x ∈ K \ W, b x) + ∑ x ∈ W, ermPay V W f b x) := by
  let g := ermPay V W f b
  have split (u : ℕ → ℚ) :
      (∑ x ∈ V \ W, u x) + (∑ x ∈ V ∩ W, u x) = ∑ x ∈ V, u x := by
    rw [show V \ W = V \ (V ∩ W) by ext x; simp only [mem_sdiff, mem_inter]; tauto]
    exact sum_sdiff inter_subset_left
  have miss : (∑ x ∈ V \ W, w x) + (∑ x ∈ V \ W, g x) ≤ ∑ x ∈ V \ W, b x := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x xm
    have xv := (mem_sdiff.mp xm).1
    apply le_trans _ (cap x xv).2
    apply add_le_add le_rfl
    rw [show g x = ermMiss W b (f x) from if_pos xv, ermMiss]
    split
    · exact bp _
    exact le_rfl
  have used : (∑ x ∈ V ∩ W, w x) ≤ ((V ∩ W).card:ℚ)*L := by
    calc
      _ ≤ ∑ _x ∈ V ∩ W, L := sum_le_sum fun x h => (cap x (mem_inter.mp h).1).1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have paid : (∑ x ∈ V ∩ W, g x) ≤ ∑ x ∈ W, g x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => erm_nn V W f bp x)
  have boundary : (∑ x ∈ V \ W, b x) ≤ (∑ x ∈ K \ W, b x) + ∑ x ∈ V, g x :=
    erm_covered bp cover
  change (∑ x ∈ V, w x) ≤ ((V ∩ W).card:ℚ)*L + ((∑ x ∈ K \ W, b x) + ∑ x ∈ W, g x)
  linarith only [miss, used, paid, split w, split g, boundary]

theorem erm_add (V : Finset ℕ) (g : ℕ → ℚ) (nn : ∀ x, 0 ≤ g x) :
    1 + (∑ x ∈ V, g x) ≤ ∏ x ∈ V, (1+g x) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V ne ih =>
    rw [sum_insert ne, prod_insert ne]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (nn x)))
    have pos : 0 ≤ ∑ y ∈ V, g y := sum_nonneg fun y _ => nn y
    linarith only [mul_nonneg (nn x) pos]

#print axioms erm_nn
#print axioms erm_image
#print axioms erm_covered
#print axioms erm_count
#print axioms erm_add

end FiveSeedForest
