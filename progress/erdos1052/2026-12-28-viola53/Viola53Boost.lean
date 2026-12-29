import Veronica53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S W : Finset ℕ} {g : ℚ}

/-- The ordinary local comparison before changing one child's boost. -/
theorem vla_step (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W) :
    ∀ r ∈ W \ arn_terminals W,
      1 ≤ llpDebit r * llbY r * ∏ p ∈ ordinaryChildren W r, llbBoost p := by
  have pr (r : ℕ) (h : r ∈ W) : 1 < r := (ced_spec D (C.1 h)).1.one_lt
  refine evg_step D C (fun r h => (llb_y_pos (pr r h)).le)
    (fun r _ => zero_le_one.trans (llp_debit r)) (fun r h => llb_boost (pr r h)) ?_ ?_
  · intro r rm p pm k edge rem supp
    have bound : llbRet p ≤ llpDebit r * llbY r := by
      by_cases wide : p ∉ llbKeys ∨ 2000 ≤ k
      · exact (llb_drop (pr p pm) (by omega) edge.ge wide).trans
          (le_mul_of_one_le_left (llb_y_pos (pr r rm)).le (llp_debit r))
      push Not at wide
      rw [shape] at supp
      exact llp_single wide.1 (eyb_smooth rem wide.2 supp) (ced_spec D (C.1 rm)).1 edge
    rw [←llb_inverse (pr p pm)]
    exact mul_le_mul_of_nonneg_right bound (zero_le_one.trans (llb_boost (pr p pm)))
  intro r rm p pm t _ lt edge
  exact llb_pair (llp_debit r) (pr r rm) (pr p pm) lt edge

def vlaBoost (q : ℕ) (g : ℚ) (p : ℕ) : ℚ :=
  if p = q then llbBoost q / g else llbBoost p

/-- If every possible parent has at least g in the local comparison,
the global terminal price improves by g. A root also satisfies the
parent hypothesis vacuously. -/
theorem vla_discount (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (qm : q ∈ W) (gp : 0 < g) (bg : g ≤ llbBoost q)
    (parents : ∀ r ∈ W, q ∣ r+1 → g ≤ llbY r * llbBoost q) :
    g * (∏ p ∈ arn_terminals W, llbY p) ≤
      (∏ r ∈ W \ arn_terminals W, llpDebit r) * arnRatio W := by
  have pr (r : ℕ) (h : r ∈ W) : 1 < r := (ced_spec D (C.1 h)).1.one_lt
  have one (p : ℕ) (pm : p ∈ W) : 1 ≤ vlaBoost q g p := by
    unfold vlaBoost
    split
    · exact (one_le_div gp).mpr bg
    exact llb_boost (pr p pm)
  have step : ∀ r ∈ W \ arn_terminals W,
      1 ≤ llpDebit r * llbY r * ∏ p ∈ ordinaryChildren W r, vlaBoost q g p := by
    intro r rm
    have rw' := (mem_sdiff.mp rm).1
    by_cases child : q ∈ ordinaryChildren W r
    · have bound := parents r rw' (mem_filter.mp child).2
      have cost : 1 ≤ llpDebit r * llbY r * vlaBoost q g q := by
        rw [vlaBoost, if_pos rfl, ←mul_div_assoc, one_le_div gp, mul_assoc]
        exact bound.trans (le_mul_of_one_le_left (gp.le.trans bound) (llp_debit r))
      apply cost.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans (llp_debit r))
        (llb_y_pos (pr r rw')).le)
      rw [←mul_prod_erase _ (vlaBoost q g) child]
      exact le_mul_of_one_le_right (zero_le_one.trans (one q qm))
        (one_le_prod fun p pm => one p (mem_filter.mp (mem_of_mem_erase pm)).1)
    have same : (∏ p ∈ ordinaryChildren W r, vlaBoost q g p) =
        ∏ p ∈ ordinaryChildren W r, llbBoost p :=
      prod_congr rfl fun p pm => if_neg (show p ≠ q from fun e => child (e ▸ pm))
    rw [same]
    exact vla_step D shape C r rm
  have raw := evg_product D C (fun p h => (llb_y_pos (pr p h)).le)
    (fun p _ => zero_le_one.trans (llp_debit p)) one step
  have cancel : g * (∏ p ∈ W, llbY p * vlaBoost q g p) = arnRatio W := by
    unfold arnRatio
    rw [←mul_prod_erase _ (fun p => llbY p * vlaBoost q g p) qm,
      ←mul_prod_erase _ (fun p : ℕ => (p:ℚ)/(p+1)) qm, ←mul_assoc]
    congr 1
    · rw [vlaBoost, if_pos rfl, ←mul_div_assoc, llb_cancel (pr q qm),
        mul_div_cancel₀ _ gp.ne']
    apply prod_congr rfl
    intro p pm
    rw [vlaBoost, if_neg (mem_erase.mp pm).1, llb_cancel (pr p (mem_of_mem_erase pm))]
  apply (mul_le_mul_of_nonneg_left raw gp.le).trans_eq
  rw [mul_left_comm, cancel]

#print axioms vla_step
#print axioms vla_discount

end FiveSeedForest
