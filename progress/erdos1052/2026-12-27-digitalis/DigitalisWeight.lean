import DigitalisLevels

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V Y : Finset ℕ} {b : Bool}

def dgtCorrection (q : ℕ) : ℕ :=
  if q ∈ deuList 53 then (q+255)/256 else 1

def dgtSave (q : ℕ) : ℕ := if q = 31 then 2^32 else 1

theorem dgt_prices :
    (∀ p ∈ deuList 53, 1 ≤ dgtCorrection p ∧ max 256 p ≤ 256*dgtCorrection p) ∧
    (∏ p ∈ deuList 53, dgtCorrection p) ≤ 2^30 := by decide +kernel

theorem dgt_unit (q : ℕ) : 1 ≤ dgtCorrection q := by
  by_cases h : q ∈ deuList 53
  · exact (dgt_prices.1 q h).1
  rw [dgtCorrection, if_neg h]

theorem dgt_product (V : Finset ℕ) : (∏ q ∈ V, dgtCorrection q) ≤ 2^30 := by
  have eq : (∏ q ∈ V ∩ deuList 53, dgtCorrection q) = ∏ q ∈ V, dgtCorrection q := by
    apply prod_subset inter_subset_left
    intro q qm out
    exact if_neg (fun h => out (mem_inter.mpr ⟨qm, h⟩))
  rw [←eq]
  exact (prod_le_prod_of_subset_of_one_le' inter_subset_right
    (fun q _ _ => dgt_unit q)).trans dgt_prices.2

theorem dgt_save (h : b = true → 31 ∈ V) :
    2^(if b then 32 else 0) ≤ ∏ q ∈ V, dgtSave q := by
  have one (p : ℕ) : 1 ≤ dgtSave p := by unfold dgtSave; split <;> decide
  split_ifs with on
  · rw [←mul_prod_erase V dgtSave (h on)]
    exact Nat.le_mul_of_pos_right _ (prod_pos fun p _ => one p)
  rw [pow_zero]
  change 0 < ∏ q ∈ V, dgtSave q
  exact prod_pos fun p _ => one p

/-- Assign 256 per dyadic place, plus a factor of 256 per nonterminal.
The latter factors will be cancelled against the chosen children. -/
theorem dgt_vertex (D : Data n S) (shape : S = crlLabels 53)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (qm : q ∈ V) :
    max 256 q * dgtSave q ≤
      256^branchCost q * dgtCorrection q * (if q ∈ arn_terminals V then 1 else 256) := by
  obtain ⟨po, out, low⟩ := (mem q).mp qm
  obtain ⟨_, pr, res⟩ := crl_plain D po out
  have cost := cyn_cost res
  have pos := dgt_unit q
  by_cases same : q = 31
  · subst q
    have val : branchCost 31 = 5 := cti_order (by decide) (by decide)
    rw [val]
    have direct : max 256 31 * dgtSave 31 ≤ 256^5 := by decide
    exact direct.trans ((Nat.le_mul_of_pos_right _ pos).trans
      (Nat.le_mul_of_pos_right _ (by split <;> decide)))
  rw [dgtSave, if_neg same, mul_one]
  have small : max 256 q ≤ 256^2 := max_le (by decide) (low.le.trans (by decide))
  split_ifs with leaf
  · rw [mul_one]
    by_cases one : branchCost q = 1
    · have support := chr_support D (deu_closed D mem) leaf
      rw [shape] at support
      rw [one, pow_one]
      exact (dgt_prices.1 q (deu_smooth (Or.inr rfl) pr res support low one)).2
    exact small.trans ((Nat.pow_le_pow_right (by decide : 0 < 256)
      (show 2 ≤ branchCost q by omega)).trans (Nat.le_mul_of_pos_right _ pos))
  have first : 256 ≤ 256^branchCost q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 256) cost
  rw [pow_two] at small
  exact small.trans (Nat.mul_le_mul_right _ (first.trans (Nat.le_mul_of_pos_right _ pos)))

theorem dgt_weight (D : Data n S) (shape : S = crlLabels 53)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (inside : b = true → 31 ∈ V) (sub : Y ⊆ V) (card : Y.card = (V \ arn_terminals V).card) :
    (∏ q ∈ V \ Y, crdPower n q) * 2^(if b then 32 else 0) ≤
      256^(∑ q ∈ V, branchCost q)*2^30 := by
  let R := arn_terminals V
  have leaves : R ⊆ V := filter_subset _ _
  have left : (∏ q ∈ V \ Y, crdPower n q) * 256^Y.card ≤ ∏ q ∈ V, max 256 q := by
    rw [←prod_sdiff (f := fun q => max 256 q) sub, ←prod_const]
    apply Nat.mul_le_mul
    · apply prod_le_prod'
      intro q qm
      obtain ⟨po, out, _⟩ := (mem q).mp (mem_sdiff.mp qm).1
      rw [(crl_plain D po out).1]
      exact le_max_right _ _
    exact prod_le_prod' fun _ _ => le_max_left _ _
  have extra : (∏ q ∈ V, if q ∈ R then 1 else (256 : ℕ)) = 256^Y.card := by
    rw [←prod_sdiff leaves]
    have empty : (∏ q ∈ R, if q ∈ R then 1 else (256 : ℕ)) = 1 :=
      prod_eq_one fun _ h => if_pos h
    rw [empty, mul_one, card, ←prod_const]
    exact prod_congr rfl fun _ h => if_neg (mem_sdiff.mp h).2
  have step := prod_le_prod' (fun q qm => dgt_vertex D shape mem (q:=q) qm)
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, extra] at step
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 256^Y.card)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul left (dgt_save inside)).trans
    (step.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dgt_product V))))

#print axioms dgt_prices
#print axioms dgt_unit
#print axioms dgt_product
#print axioms dgt_save
#print axioms dgt_vertex
#print axioms dgt_weight

end FiveSeedForest
