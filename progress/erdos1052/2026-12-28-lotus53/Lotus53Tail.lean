import Lotus53Free

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {q n : ℕ} {S L : Finset ℕ}

/-- Exactly the actual terminal members of the common 40-key set. -/
noncomputable def lotChosen (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  arn_terminals (anchorForest n S) ∩ lotKeys

theorem lot_tail_pos : 0 < lotTail :=
  mul_pos (llb_y_pos (by decide : 1 < 131071))
    (mul_pos (llb_y_pos (by decide : 1 < 524287)) (by norm_num [lotLoss]))

/-- A designated bare price can always be included in the lower bound,
even if the corresponding Mersenne prime is absent. -/
theorem lot_remove {u : ℚ} (pr : ∀ q ∈ L, 1 < q) (qp : 1 < q)
    (rest : u ≤ ∏ p ∈ L.erase q, llbY p) :
    llbY q * u ≤ ∏ p ∈ L, llbY p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest (llb_y_pos qp).le)
  by_cases hit : q ∈ L
  · rw [mul_prod_erase L llbY hit]
  rw [erase_eq_of_notMem hit]
  exact mul_le_of_le_one_left (prod_nonneg fun p h => (llb_y_pos (pr p h)).le)
    (lot_unit q)

theorem lot_free (D : Data n S)
    (sub : L ⊆ cedFree n S) (miss : ∀ q ∈ L, q ∉ lotKeys) :
    lotTail ≤ ∏ q ∈ L, llpCredit q := by
  have pr (q : ℕ) (qm : q ∈ L) := (ced_form D (sub qm)).1.one_lt
  have nn (q : ℕ) (qm : q ∈ L) := (llb_y_pos (pr q qm)).le
  apply le_trans _ (prod_le_prod nn
    (fun q h => le_mul_of_one_le_right (nn q h) (llp_debit q)))
  have first : L.erase 131071 ⊆ L := erase_subset _ _
  have second : (L.erase 131071).erase 524287 ⊆ L := (erase_subset _ _).trans first
  unfold lotTail
  refine lot_remove pr (by decide : 1 < 131071) ?_
  refine lot_remove (fun p h => pr p (first h)) (by decide : 1 < 524287) ?_
  exact lot_series D (second.trans sub) (fun _ h => miss _ (second h)) (by simp) (by simp)

/-- After the common selection, all paid keys cost at least one. The
remaining free keys consume only the two bare prices and the odd tail. -/
theorem lot_tail (D : Data n S) (shape : S = crlLabels 53) :
    lotTail ≤ ∏ q ∈ arn_terminals (anchorForest n S) \ lotChosen n S, llpCredit q := by
  let R := arn_terminals (anchorForest n S) \ lotChosen n S
  let pay (q : ℕ) := ∃ s ∈ S, s ∣ q+1
  have leaf (q : ℕ) (h : q ∈ R) := (mem_sdiff.mp h).1
  have miss (q : ℕ) (h : q ∈ R) : q ∉ lotKeys :=
    fun hit => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨leaf q h, hit⟩)
  have paid : 1 ≤ ∏ q ∈ R.filter pay, llpCredit q := by
    apply one_le_prod
    intro q qm
    obtain ⟨rm, hp⟩ := mem_filter.mp qm
    exact lot_paid D shape (leaf q rm) (miss q rm) hp
  have free : lotTail ≤ ∏ q ∈ R.filter (fun q => ¬ pay q), llpCredit q := by
    apply lot_free D
    · intro q qm
      obtain ⟨rm, hp⟩ := mem_filter.mp qm
      exact mem_filter.mpr ⟨leaf q rm, hp⟩
    exact fun q qm => miss q (mem_filter.mp qm).1
  have step := free.trans (le_mul_of_one_le_left ((lot_tail_pos).le.trans free) paid)
  rw [prod_filter_mul_prod_filter_not] at step
  exact step

#print axioms lot_tail_pos
#print axioms lot_remove
#print axioms lot_free
#print axioms lot_tail

end FiveSeedForest
