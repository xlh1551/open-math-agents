import Tussilago53Closed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n F : ℕ} {S K R : Finset ℕ}

/-- Every ordinary child of a vertex of K stays in K. Terminal
status therefore agrees with the full forest on that subset. -/
theorem tus_terminals (C : chrClosed n S K) (sub : K ⊆ anchorForest n S) :
    arn_terminals K = K ∩ arn_terminals (anchorForest n S) := by
  ext q
  constructor
  · intro h
    obtain ⟨qm, leaf⟩ := mem_filter.mp h
    refine mem_inter.mpr ⟨qm, mem_filter.mpr ⟨sub qm, ?_⟩⟩
    intro p pm dv
    exact leaf p (C.2 q qm p ((chr_anchor n S).1 pm) dv) dv
  intro h
  obtain ⟨qm, leaf⟩ := mem_inter.mp h
  exact mem_filter.mpr ⟨qm, fun p pm => (mem_filter.mp leaf).2 p (sub pm)⟩

theorem tus_selected (C : chrClosed n S K) (sub : K ⊆ anchorForest n S) :
    arn_terminals K ∩ lotKeys = K ∩ lotChosen n S := by
  rw [tus_terminals C sub, inter_assoc, lotChosen]

/-- Lotus's tail estimate on an arbitrary subset of the unselected
terminals. This bound is applied to the two sides separately. -/
theorem tus_tail (D : Data n S) (shape : S = crlLabels 53)
    (sub : R ⊆ arn_terminals (anchorForest n S) \ lotChosen n S) :
    lotTail ≤ ∏ q ∈ R, llpCredit q := by
  let pay (q : ℕ) := ∃ s ∈ S, s ∣ q+1
  have leaf (q : ℕ) (h : q ∈ R) := (mem_sdiff.mp (sub h)).1
  have miss (q : ℕ) (h : q ∈ R) : q ∉ lotKeys :=
    fun hit => (mem_sdiff.mp (sub h)).2 (mem_inter.mpr ⟨leaf q h, hit⟩)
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
  have step := free.trans (le_mul_of_one_le_left (lot_tail_pos.le.trans free) paid)
  rw [prod_filter_mul_prod_filter_not] at step
  exact step

def tusBound (K X : Finset ℕ) : Prop :=
  lotTail * (∏ q ∈ X, llbY q) ≤
    (∏ s ∈ crlLabels 53, llpRate s ^ (charge K s - charge X s)) * arnRatio K

/-- Charge only the restricted forest after subtracting its own
selected terminals. -/
theorem tus_price (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S K) (sub : K ⊆ anchorForest n S) :
    tusBound K (K ∩ lotChosen n S) := by
  let X := K ∩ lotChosen n S
  have sel : X ⊆ arn_terminals K := by
    unfold X
    rw [←tus_selected C sub]
    exact inter_subset_left
  have rest : arn_terminals K \ X ⊆ arn_terminals (anchorForest n S) \ lotChosen n S := by
    intro q h
    obtain ⟨leaf, miss⟩ := mem_sdiff.mp h
    rw [tus_terminals C sub] at leaf
    obtain ⟨qm, full⟩ := mem_inter.mp leaf
    exact mem_sdiff.mpr ⟨full, fun hit => miss (mem_inter.mpr ⟨qm, hit⟩)⟩
  have nn : 0 ≤ ∏ q ∈ X, llbY q := prod_nonneg fun _ h =>
    (llb_y_pos (ced_spec D (C.1 (mem_inter.mp h).1)).1.one_lt).le
  unfold tusBound
  rw [mul_comm lotTail]
  exact (mul_le_mul_of_nonneg_left (tus_tail D shape rest) nn).trans
    (llp_complete D shape C (Subset.refl K) sel)

theorem tus_residual (n : ℕ) (S K : Finset ℕ) :
    (anchorForest n S \ K) ∩ lotChosen n S = lotChosen n S \ (K ∩ lotChosen n S) := by
  ext q
  have sub : q ∈ lotChosen n S → q ∈ anchorForest n S := fun h => lot_inside n S h
  simp only [mem_inter, mem_sdiff]
  tauto

/-- A binary divisor gives a price for its own selected keys and
another price for exactly the complementary selection. -/
theorem tus_prices (D : Data n S) (shape : S = crlLabels 53)
    (div : F ∣ 2^padicValNat 2 n+1) (no : ¬3 ∣ F) :
    let W := forest (ordinary n S) F
    let X := W ∩ lotChosen n S
    tusBound W X ∧ tusBound (anchorForest n S \ W) (lotChosen n S \ X) := by
  intro W X
  obtain ⟨inside, left, right⟩ := tus_closed D div no
  have rest := tus_price D shape right sdiff_subset
  rw [tus_residual] at rest
  exact ⟨tus_price D shape left inside, rest⟩

#print axioms tus_terminals
#print axioms tus_selected
#print axioms tus_tail
#print axioms tus_price
#print axioms tus_residual
#print axioms tus_prices

end FiveSeedForest
