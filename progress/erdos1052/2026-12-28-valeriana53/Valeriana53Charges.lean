import Vaccinium53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {b : Bool} {L H K : Finset ℕ}

/-- A state records the labels still charged after removing the selected
keys, followed by the selected keys themselves. -/
abbrev ValState := Finset ℕ × Finset ℕ

def valBudget (b : Bool) : Finset ℕ := if b then {17} else {17,53}

def valZ (L K : Finset ℕ) : Finset ℕ :=
  (crlLabels 53).filter fun s => 0 < ulmRest L K s

def valCap (b : Bool) (L H : Finset ℕ) : Prop :=
  ∀ s ∈ crlLabels 53, ulmRest L H s ≤ tulSpare b s

def valRate (Z : Finset ℕ) : ℚ := ∏ s ∈ Z, llpRate s

def valBase (Z : Finset ℕ) : ℚ := 3 * ((∏ s ∈ Z, s : ℕ) : ℚ) / valRate Z

def valOf (L K : Finset ℕ) : ValState := (valZ L K, K ∩ L)

noncomputable def valState (n : ℕ) (S : Finset ℕ) (t : ℕ) : ValState :=
  valOf (lotChosen n S) (arnForest n S t)

theorem val_sub (cap : valCap b L H) (sub : K ⊆ H) : valZ L K ⊆ valBudget b := by
  intro s sm
  obtain ⟨mem, pos⟩ := mem_filter.mp sm
  have bound := (ulm_mono sub L s).trans (cap s mem)
  rcases ulm_label (pos.trans_le bound) with rfl | ⟨rfl, rfl⟩
  · cases b <;> decide
  decide

theorem val_unit (cap : valCap b L H) (sub : K ⊆ H)
    (s : ℕ) (sm : s ∈ crlLabels 53) :
    ulmRest L K s = if s ∈ valZ L K then 1 else 0 := by
  have bound := (ulm_mono sub L s).trans (cap s sm)
  have one : tulSpare b s ≤ 1 := by unfold tulSpare; split_ifs <;> decide
  simp only [valZ, mem_filter, sm, true_and]
  split <;> omega

theorem val_prod {α : Type} [CommMonoid α] (f : ℕ → α) (cap : valCap b L H)
    (sub : K ⊆ H) :
    (∏ s ∈ crlLabels 53, f s ^ ulmRest L K s) = ∏ s ∈ valZ L K, f s := by
  unfold valZ
  rw [prod_filter]
  apply prod_congr rfl
  intro s sm
  rw [val_unit cap sub s sm]
  simp only [valZ, mem_filter, sm, true_and]
  split <;> simp

theorem val_odd (cap : valCap b L H) (sub : K ⊆ H) :
    aubOdd (crlLabels 53) K = (∏ s ∈ valZ L K, s) * aubOdd (crlLabels 53) (K ∩ L) := by
  have eq : K \ (K ∩ L) = K \ L := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [←tus_odd (crlLabels 53) (show K ∩ L ⊆ K from inter_subset_left), eq]
  exact congrArg (· * aubOdd (crlLabels 53) (K ∩ L)) (val_prod (fun s => s) cap sub)

theorem val_price (cap : valCap b L H) (sub : K ⊆ H)
    (price : tusBound K (K ∩ L)) :
    lotTail * urtP (K ∩ L) ≤ valRate (valZ L K) * arnRatio K := by
  have same : (∏ s ∈ crlLabels 53, llpRate s ^ (charge K s - charge (K ∩ L) s)) =
      valRate (valZ L K) := by
    unfold valRate
    rw [←val_prod llpRate cap sub]
    apply prod_congr rfl
    intro s _
    rw [←ulm_rest L K s, Nat.add_sub_cancel]
  unfold tusBound at price
  rw [same] at price
  exact price

theorem val_rate (Z : Finset ℕ) : 0 < valRate Z :=
  prod_pos (fun s _ => zero_lt_one.trans_le (llp_rate s))

theorem val_debit (cap : valCap b L H) (sub : K ⊆ H) :
    valRate (valZ L K) * valRate (valZ L (H \ K)) ≤ valRate (valBudget b) := by
  have full : (∏ s ∈ crlLabels 53, llpRate s ^ tulSpare b s) = valRate (valBudget b) := by
    cases b <;> decide +kernel
  rw [←full, valRate, valRate, ←val_prod llpRate cap sub, ←val_prod llpRate cap sdiff_subset,
    ←prod_mul_distrib]
  apply prod_le_prod (fun s _ => mul_nonneg
    (pow_nonneg (zero_le_one.trans (llp_rate s)) _) (pow_nonneg (zero_le_one.trans (llp_rate s)) _))
  intro s sm
  rw [←pow_add, add_comm, ulm_add sub L s]
  exact pow_le_pow_right₀ (llp_rate s) (cap s sm)

#print axioms val_sub
#print axioms val_unit
#print axioms val_prod
#print axioms val_odd
#print axioms val_price
#print axioms val_rate
#print axioms val_debit

end FiveSeedForest
