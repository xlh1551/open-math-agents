import FrangipaniFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (m : EybMode) {q n : ℕ} {S L : Finset ℕ}

/-- Exactly the actual terminal members of the common 46-key set. -/
noncomputable def fgpChosen (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  arn_terminals (anchorForest n S) ∩ fgpKeys

theorem fgp_tail_pos : 0 < fgpTail m :=
  mul_pos (eyb_y_pos m (by decide : 1 < 131071))
    (mul_pos (eyb_y_pos m (by decide : 1 < 524287)) (by norm_num [fgpLoss]))

/-- A designated bare price can always be included in the lower bound,
even if the corresponding Mersenne prime is absent. -/
theorem fgp_remove {u : ℚ} (pr : ∀ q ∈ L, 1 < q) (qp : 1 < q)
    (rest : u ≤ ∏ p ∈ L.erase q, eybY m p) :
    eybY m q * u ≤ ∏ p ∈ L, eybY m p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest (eyb_y_pos m qp).le)
  by_cases hit : q ∈ L
  · rw [mul_prod_erase L (eybY m) hit]
  rw [erase_eq_of_notMem hit]
  exact mul_le_of_le_one_left (prod_nonneg fun p h => (eyb_y_pos m (pr p h)).le)
    (fgp_unit m q)

theorem fgp_free (D : Data n S) (bad : ¬4 ∣ n.factorization 11)
    (sub : L ⊆ cedFree n S) (miss : ∀ q ∈ L, q ∉ fgpKeys) :
    fgpTail m ≤ ∏ q ∈ L, ffwCredit m q := by
  have pr (q : ℕ) (qm : q ∈ L) := (ced_form D (sub qm)).1.one_lt
  have nn (q : ℕ) (qm : q ∈ L) := (eyb_y_pos m (pr q qm)).le
  apply le_trans _ (prod_le_prod nn
    (fun q h => le_mul_of_one_le_right (nn q h) (ffw_debit m q)))
  have first : L.erase 131071 ⊆ L := erase_subset _ _
  have second : (L.erase 131071).erase 524287 ⊆ L := (erase_subset _ _).trans first
  unfold fgpTail
  refine fgp_remove m pr (by decide : 1 < 131071) ?_
  refine fgp_remove m (fun p h => pr p (first h)) (by decide : 1 < 524287) ?_
  exact fgp_series m D bad (second.trans sub) (fun _ h => miss _ (second h)) (by simp) (by simp)

/-- After the common selection, all paid keys cost at least one. The
remaining free keys consume only the two bare prices and the odd tail. -/
theorem fgp_tail (D : Data n S) (shape : S = crlLabels 53)
    (bad : ¬4 ∣ n.factorization 11) :
    fgpTail m ≤ ∏ q ∈ arn_terminals (anchorForest n S) \ fgpChosen n S, ffwCredit m q := by
  let R := arn_terminals (anchorForest n S) \ fgpChosen n S
  let pay (q : ℕ) := ∃ s ∈ S, s ∣ q+1
  have leaf (q : ℕ) (h : q ∈ R) := (mem_sdiff.mp h).1
  have miss (q : ℕ) (h : q ∈ R) : q ∉ fgpKeys :=
    fun hit => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨leaf q h, hit⟩)
  have paid : 1 ≤ ∏ q ∈ R.filter pay, ffwCredit m q := by
    apply one_le_prod
    intro q qm
    obtain ⟨rm, hp⟩ := mem_filter.mp qm
    exact fgp_paid m D shape (leaf q rm) (miss q rm) hp
  have free : fgpTail m ≤ ∏ q ∈ R.filter (fun q => ¬ pay q), ffwCredit m q := by
    apply fgp_free m D bad
    · intro q qm
      obtain ⟨rm, hp⟩ := mem_filter.mp qm
      exact mem_filter.mpr ⟨leaf q rm, hp⟩
    exact fun q qm => miss q (mem_filter.mp qm).1
  have step := free.trans (le_mul_of_one_le_left ((fgp_tail_pos m).le.trans free) paid)
  rw [prod_filter_mul_prod_filter_not] at step
  exact step

#print axioms fgp_tail_pos
#print axioms fgp_remove
#print axioms fgp_free
#print axioms fgp_tail

end FiveSeedForest
