import Trigonella53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S T X : Finset ℕ}

/-- Simultaneous deletion of a selected vertex leaves the difference unchanged. -/
theorem tul_diff (sel : q ∈ X) : T.erase q \ X.erase q = T \ X := by
  ext r
  by_cases eq : r = q
  · subst r
    simp [sel]
  simp [eq]

/-- A forest without an edge into q remains closed after deleting q.
No other vertex changes its terminal status. -/
theorem tul_closed (C : chrClosed n S T) (no : ∀ r ∈ T, ¬q ∣ r+1) :
    chrClosed n S (T.erase q) ∧ arn_terminals (T.erase q) = (arn_terminals T).erase q := by
  constructor
  · refine ⟨(erase_subset _ _).trans C.1, ?_⟩
    intro r rm p pm dv
    have rt := mem_of_mem_erase rm
    exact mem_erase.mpr ⟨fun eq => no r rt (eq ▸ dv), C.2 r rt p pm dv⟩
  ext r
  constructor
  · intro h
    obtain ⟨rm, leaf⟩ := mem_filter.mp h
    obtain ⟨ne, rt⟩ := mem_erase.mp rm
    refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨rt, ?_⟩⟩
    intro p pm
    by_cases eq : p = q
    · subst p
      exact no r rt
    exact leaf p (mem_erase.mpr ⟨eq, pm⟩)
  intro h
  obtain ⟨ne, leaf⟩ := mem_erase.mp h
  obtain ⟨rt, free⟩ := mem_filter.mp leaf
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, rt⟩, fun p pm => free p (mem_of_mem_erase pm)⟩

/-- A selected root has its full ratio instead of its discounted price.
The debit on all nonselected vertices is unchanged. -/
theorem tul_price (D : Data n S) (shape : S = crlLabels 53)
    (sel : q ∈ lotChosen n S) (no : ∀ r ∈ anchorForest n S, ¬q ∣ r+1) :
    (q : ℚ)/(q+1) * ((∏ p ∈ (lotChosen n S).erase q, llbY p) * lotTail) ≤
      (∏ s ∈ crlLabels 53, llpRate s ^ (charge (sourceForest n S 2) s -
        charge (lotChosen n S) s)) * arnRatio (anchorForest n S) := by
  let T := sourceForest n S 2
  let H := anchorForest n S
  let X := lotChosen n S
  have sub : H ⊆ T := fun _ h => mem_of_mem_erase h
  have leaves : X ⊆ arn_terminals H := inter_subset_left
  have inT := (lot_inside n S).trans sub
  obtain ⟨C, eq⟩ := tul_closed (chr_anchor n S) no
  have selected : X.erase q ⊆ arn_terminals (H.erase q) := by
    rw [eq]
    exact erase_subset_erase q leaves
  have step := llp_complete D shape C (erase_subset_erase q sub) selected
  rw [eq, tul_diff sel, ←llp_difference (erase_subset_erase q inT), tul_diff sel,
    llp_difference inT] at step
  have nn : 0 ≤ ∏ p ∈ X.erase q, llbY p := prod_nonneg fun _ h =>
    (llb_y_pos (ced_spec D ((chr_anchor n S).1
      (lot_inside n S (mem_of_mem_erase h)))).1.one_lt).le
  have lower := (mul_le_mul_of_nonneg_left (lot_tail D shape) nn).trans step
  have scaled := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (q : ℚ)/(q+1))
  have restore : (q : ℚ)/(q+1) * arnRatio (H.erase q) = arnRatio H :=
    mul_prod_erase H (fun p : ℕ => (p : ℚ)/(p+1)) (lot_inside n S sel)
  exact scaled.trans_eq (by rw [mul_left_comm, restore])

#print axioms tul_diff
#print axioms tul_closed
#print axioms tul_price

end FiveSeedForest
