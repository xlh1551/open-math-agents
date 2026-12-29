import Viola53Boost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q z : ℕ} {S W X : Finset ℕ} {g : ℚ}

/-- The boost reduction survives paying for the unselected terminals. -/
theorem vla_price (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (sub : W ⊆ anchorForest n S) (one : ulmOne (lotChosen n S) W z) (zm : z ∈ crlLabels 53)
    (qm : q ∈ W) (gp : 0 < g) (bg : g ≤ llbBoost q)
    (parents : ∀ r ∈ W, q ∣ r+1 → g ≤ llbY r * llbBoost q) :
    g * (lotTail * urtP (W ∩ lotChosen n S)) ≤ llpRate z * arnRatio W := by
  let E := W ∩ lotChosen n S
  let T := arn_terminals W
  have sel : E ⊆ T := by
    unfold E
    rw [←tus_selected C sub]
    exact inter_subset_left
  have rest : T \ E ⊆ arn_terminals (anchorForest n S) \ lotChosen n S := by
    intro p h
    obtain ⟨leaf, miss⟩ := mem_sdiff.mp h
    change p ∈ arn_terminals W at leaf
    rw [tus_terminals C sub] at leaf
    obtain ⟨pm, full⟩ := mem_inter.mp leaf
    exact mem_sdiff.mpr ⟨full, fun hit => miss (mem_inter.mpr ⟨pm, hit⟩)⟩
  have nn : 0 ≤ urtP E := prod_nonneg fun _ h =>
    (llb_y_pos (ced_spec D (C.1 (mem_inter.mp h).1)).1.one_lt).le
  have tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (tus_tail D shape rest) nn) gp.le
  apply tail.trans
  have inside : T \ E ⊆ W \ E :=
    fun _ h => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
  have diff : (W \ E) \ (T \ E) = W \ T := by
    ext p
    simp only [mem_sdiff]
    have h : p ∈ E → p ∈ T := fun m => sel m
    tauto
  have debit : (∏ r ∈ W \ T, llpDebit r) * (∏ r ∈ T \ E, llpDebit r) =
      llpRate z := by
    rw [←diff, prod_sdiff inside, llp_difference (show E ⊆ W from inter_subset_left)]
    have eq (s : ℕ) (sm : s ∈ crlLabels 53) :
        charge W s - charge E s = if s = z then 1 else 0 := by
      rw [show E = W ∩ lotChosen n S from rfl, ←ulm_rest (lotChosen n S) W s,
        Nat.add_sub_cancel, one s sm]
    rw [prod_eq_single_of_mem z zm, eq z zm, if_pos rfl, pow_one]
    intro s mem ne
    rw [eq s mem, if_neg ne, pow_zero]
  have low := vla_discount D shape C qm gp bg parents
  unfold llpCredit urtP
  rw [prod_mul_distrib, mul_right_comm (∏ p ∈ T \ E, llbY p), prod_sdiff sel, ←mul_assoc]
  apply (mul_le_mul_of_nonneg_right low
    (prod_nonneg (fun r _ => zero_le_one.trans (llp_debit r)))).trans_eq
  rw [mul_right_comm, debit]

theorem vla_parent (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (sub : W ⊆ anchorForest n S) (one : ulmOne (lotChosen n S) W z) (zm : z ∈ crlLabels 53)
    (qm : q ∈ W) (gp : 0 < g) (bg : g ≤ llbBoost q)
    (tight : llpRate z * arnRatio W < g * (lotTail * urtP (W ∩ lotChosen n S))) :
    ∃ r ∈ W, q ∣ r+1 ∧ llbY r * llbBoost q < g := by
  by_contra! none
  exact tight.not_ge (vla_price D shape C sub one zm qm gp bg none)

#print axioms vla_price
#print axioms vla_parent

end FiveSeedForest
