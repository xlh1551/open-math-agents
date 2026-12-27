import ComfreyEntry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S L : Finset ℕ}

theorem cmz_uniform (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) (miss : cmzWitness s ∉ L) :
    cmzLater s ^ L.card ≤ ∏ q ∈ L, cmzA q := by
  obtain ⟨a, ab, _⟩ := cmz_table D sm
  rw [←prod_const]
  apply prod_le_prod (fun _ _ => a.le.trans ab)
  intro q qm
  exact cmz_later D sm (sub qm) (labels q qm) (fun e => miss (e ▸ qm))

theorem cmz_product (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) :
    cmzFactor s L.card ≤ ∏ q ∈ L, cmzA q := by
  obtain ⟨a, ab, _⟩ := cmz_table D sm
  by_cases hit : cmzWitness s ∈ L
  · have bound := cmz_uniform D sm ((erase_subset (cmzWitness s) L).trans sub)
      (fun q qm => labels q (mem_of_mem_erase qm)) (notMem_erase _ _)
    have first := cmz_first D sm (sub hit) (labels _ hit)
    rw [←card_erase_add_one hit, cmzFactor, ←mul_prod_erase L cmzA hit]
    exact mul_le_mul first bound (pow_nonneg (a.le.trans ab) _) (cmz_nonneg D (sub hit))
  apply le_trans _ (cmz_uniform D sm sub labels hit)
  cases L.card with
  | zero => simp [cmzFactor]
  | succ k =>
    rw [cmzFactor, pow_succ']
    exact mul_le_mul_of_nonneg_right ab (pow_nonneg (a.le.trans ab) _)

theorem cmz_group (D : Data n S) (sm : s ∈ S) :
    cmzFactor s (charge (sourceForest n S 2) s) ≤ ∏ q ∈ ctrGroup n S s, cmzA q :=
  (cmz_anti D sm (ctr_count D sm)).trans
    (cmz_product D sm (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

#print axioms cmz_uniform
#print axioms cmz_product
#print axioms cmz_group

end FiveSeedForest
