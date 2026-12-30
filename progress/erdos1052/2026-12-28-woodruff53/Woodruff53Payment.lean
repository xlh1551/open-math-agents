import Woodruff53Roots

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p q z : ℕ} {S : Finset ℕ}

/-- A factor of the shifted root must fit the spare budget.
Only a single use of either label remains. -/
theorem wdr_charge (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ (arnU (padicValNat 2 n)).primeFactors) (zm : z ∈ S) (dv : z ∣ p+1) :
    (z = 17 ∨ (z = 53 ∧ 13567 ∉ lotChosen n S)) ∧
    ¬z^2 ∣ p+1 ∧
    ∀ q ∈ anchorForest n S \ lotChosen n S, z ∣ q+1 → q = p := by
  have pp := (wdr_root D large cost at60 pm).2.1
  obtain ⟨b, sel, _⟩ := val_complete D large cost at60
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have shape := (scl_equality D large cost).1
  have cap := ulm_cap b vector sel z (shape ▸ zm)
  let W := anchorForest n S \ lotChosen n S
  have pr := ((D.repeated z).mp zm).1
  have hit : z ∣ shiftProduct W := dv.trans (dvd_prod_of_mem (fun r : ℕ => r+1) pp)
  have pos : 0 < shiftProduct W := prod_pos fun _ _ => Nat.succ_pos _
  have used : 0 < ulmRest (lotChosen n S) (anchorForest n S) z :=
    pr.factorization_pos_of_dvd pos.ne' hit
  have one : tulSpare b z ≤ 1 := by unfold tulSpare; split_ifs <;> decide
  refine ⟨?_, vlt_once pr pp dv (cap.trans one)⟩
  rcases ulm_label (used.trans_le cap) with h | ⟨h, hb⟩
  · exact Or.inl h
  right
  refine ⟨h, ?_⟩
  rw [sel, hb]
  decide +kernel

theorem wdr_paid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ (arnU (padicValNat 2 n)).primeFactors) (res : p % 8 = 3) :
    17 ∣ p+1 ∨ 53 ∣ p+1 := by
  have pp := (wdr_root D large cost at60 pm).2.1
  obtain ⟨ne, inside⟩ := mem_erase.mp ((chr_anchor n S).1 (mem_sdiff.mp pp).1)
  obtain ⟨z, zm, _, dv⟩ := aph_supplier D inside ne res
  rcases (wdr_charge D large cost at60 pm zm dv).1 with rfl | ⟨rfl, _⟩
  · exact Or.inl dv
  exact Or.inr dv

#print axioms wdr_charge
#print axioms wdr_paid

end FiveSeedForest
