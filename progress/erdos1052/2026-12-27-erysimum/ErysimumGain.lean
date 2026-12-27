import EremurusDyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S V W K : Finset ℕ} {f B : ℕ → ℕ} {b w : ℕ → ℚ} {d : ℚ}

/-- Missing vertices pass their accumulated prices along the same edges as
in Eremurus. Retain the individual prices of the present vertices. -/
theorem eys_credit (bp : ∀ x, 0 ≤ b x)
    (cover : ∀ x ∈ V, x ∈ W ∨ x ∈ K ∨ x ∈ V.image f)
    (step : ∀ x ∈ V, w x + b (f x) ≤ b x) :
    (∑ x ∈ V, w x) - (∑ x ∈ V ∩ W, w x) ≤
      (∑ x ∈ K \ W, b x) + ∑ x ∈ W, ermPay V W f b x := by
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
    apply le_trans _ (step x xv)
    apply add_le_add le_rfl
    rw [show g x = ermMiss W b (f x) from if_pos xv, ermMiss]
    split
    · exact bp _
    exact le_rfl
  have paid : (∑ x ∈ V ∩ W, g x) ≤ ∑ x ∈ W, g x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => erm_nn V W f bp x)
  have boundary : (∑ x ∈ V \ W, b x) ≤ (∑ x ∈ K \ W, b x) + ∑ x ∈ V, g x :=
    erm_covered bp cover
  change (∑ x ∈ V, w x) - (∑ x ∈ V ∩ W, w x) ≤ (∑ x ∈ K \ W, b x) + ∑ x ∈ W, g x
  linarith only [miss, paid, split w, split g, boundary]

/-- The budget bounds the total price of the missing vertices, with no
restriction on how the prices are distributed among the present ones. -/
theorem eys_gain (D : Data n S) (C : chrClosed n S W) (dp : 0 ≤ d)
    (bp : ∀ x, 0 ≤ b x)
    (cover : ∀ x ∈ V, x ∈ W ∨ x ∈ K ∨ x ∈ V.image f)
    (step : ∀ x ∈ V, w x + b (f x) ≤ b x)
    (keys : ∀ x ∈ K \ W, 1 < x ∧ (1+b x) * ctiY false x ≤ 1)
    (edge : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → 2 ≤ B q ∧
      (1+b (f q)) * ((q:ℚ)-ctiC false q) ≤ (q:ℚ)-2/(B q:ℚ))
    (limit : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → q ∈ W →
      ∀ r ∈ W, ∀ k : ℕ, r+1 = q*k → (∀ x ∈ W, x ∣ r+1 → q ≤ x) → B q ≤ k)
    (H : d * arnRatio W ≤ (∏ x ∈ arn_terminals W, ctiY false x) *
      (∏ x ∈ K \ W, ctiY false x)) :
    d * (1 + (∑ x ∈ V, w x) - (∑ x ∈ V ∩ W, w x)) ≤ 1 := by
  let A := ∑ x ∈ W, ermPay V W f b x
  let Z := ∑ x ∈ K \ W, b x
  have nn := erm_nn V W f bp
  have ap : 0 ≤ A := sum_nonneg fun x _ => nn x
  have zp : 0 ≤ Z := sum_nonneg fun x _ => bp x
  have lower : 1 + (∑ x ∈ V, w x) - (∑ x ∈ V ∩ W, w x) ≤ (1+A)*(1+Z) := by
    have used : (∑ x ∈ V, w x) - (∑ x ∈ V ∩ W, w x) ≤ Z + A :=
      eys_credit bp cover step
    linarith only [used, mul_nonneg ap zp]
  have forest := erm_forest D C _ nn (erm_adjust D C edge limit)
  have free := erm_keys bp keys
  have pos : 0 < arnRatio W := by
    unfold arnRatio
    apply prod_pos
    intro q qm
    have h := (ced_spec D (C.1 qm)).1.pos
    positivity
  have nz : 0 ≤ (1+Z)*(∏ x ∈ K \ W, ctiY false x) :=
    mul_nonneg (add_nonneg zero_le_one zp)
      (prod_nonneg fun x xm => (cti_y_pos false (keys x xm).1).le)
  apply (mul_le_mul_of_nonneg_left lower dp).trans
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ((1+A)*(1+Z))*(d*arnRatio W) := by ring
    _ ≤ ((1+A)*(1+Z))*((∏ x ∈ arn_terminals W, ctiY false x) *
        (∏ x ∈ K \ W, ctiY false x)) := mul_le_mul_of_nonneg_left H
      (mul_nonneg (add_nonneg zero_le_one ap) (add_nonneg zero_le_one zp))
    _ = ((1+A)*(∏ x ∈ arn_terminals W, ctiY false x)) *
        ((1+Z)*(∏ x ∈ K \ W, ctiY false x)) := mul_mul_mul_comm _ _ _ _
    _ ≤ arnRatio W * 1 := mul_le_mul forest free nz pos.le
    _ = 1 * arnRatio W := mul_comm _ _

#print axioms eys_credit
#print axioms eys_gain

end FiveSeedForest
