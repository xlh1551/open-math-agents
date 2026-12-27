import CitrusEntry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S L : Finset ℕ}

theorem clk_uniform (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) (miss : clkWitness s ∉ L) :
    clkLater s ^ L.card ≤ ∏ q ∈ L, clkA q := by
  obtain ⟨a, ab, _⟩ := clk_table D sm
  rw [←prod_const]
  apply prod_le_prod (fun _ _ => a.le.trans ab)
  intro q qm
  exact clk_later D sm (sub qm) (labels q qm) (fun e => miss (e ▸ qm))

theorem clk_product (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) :
    clkFactor s L.card ≤ ∏ q ∈ L, clkA q := by
  obtain ⟨a, ab, _⟩ := clk_table D sm
  by_cases hit : clkWitness s ∈ L
  · have bound := clk_uniform D sm ((erase_subset (clkWitness s) L).trans sub)
      (fun q qm => labels q (mem_of_mem_erase qm)) (notMem_erase _ _)
    have first := clk_first D sm (sub hit) (labels _ hit)
    rw [←card_erase_add_one hit, clkFactor, ←mul_prod_erase L clkA hit]
    exact mul_le_mul first bound (pow_nonneg (a.le.trans ab) _) (clk_nonneg D (sub hit))
  apply le_trans _ (clk_uniform D sm sub labels hit)
  cases L.card with
  | zero => simp [clkFactor]
  | succ k =>
    rw [clkFactor, pow_succ']
    exact mul_le_mul_of_nonneg_right ab (pow_nonneg (a.le.trans ab) _)

theorem clk_group (D : Data n S) (sm : s ∈ S) :
    clkFactor s (charge (sourceForest n S 2) s) ≤ ∏ q ∈ ctrGroup n S s, clkA q :=
  (clk_anti D sm (ctr_count D sm)).trans
    (clk_product D sm (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

#print axioms clk_uniform
#print axioms clk_product
#print axioms clk_group

end FiveSeedForest
