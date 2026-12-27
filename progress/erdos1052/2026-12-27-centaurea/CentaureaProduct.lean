import CentaureaEntry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S L : Finset ℕ}

noncomputable def ctrGroup (n : ℕ) (S : Finset ℕ) (s : ℕ) :=
  (cedPaid n S).filter fun q => s ∣ q+1

theorem ctr_uniform (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) (miss : ctrBase s ∉ L) :
    ctrLater s ^ L.card ≤ ∏ q ∈ L, cedY q := by
  obtain ⟨a, ab, _, _⟩ := ctr_table D sm
  rw [←prod_const]
  apply prod_le_prod (fun _ _ => a.le.trans ab)
  intro q qm
  exact ctr_later D sm (sub qm) (labels q qm) (fun e => miss (e ▸ qm))

theorem ctr_product (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) :
    ctrFactor s L.card ≤ ∏ q ∈ L, cedY q := by
  obtain ⟨a, ab, _, first⟩ := ctr_table D sm
  by_cases hit : ctrBase s ∈ L
  · have bound := ctr_uniform D sm ((erase_subset (ctrBase s) L).trans sub)
      (fun q qm => labels q (mem_of_mem_erase qm)) (notMem_erase _ _)
    rw [←card_erase_add_one hit, ctrFactor, ←mul_prod_erase L cedY hit, ←first]
    exact mul_le_mul_of_nonneg_left bound a.le
  apply le_trans _ (ctr_uniform D sm sub labels hit)
  cases L.card with
  | zero => simp [ctrFactor]
  | succ k =>
    rw [ctrFactor, pow_succ']
    exact mul_le_mul_of_nonneg_right ab (pow_nonneg (a.le.trans ab) _)

theorem ctr_count (D : Data n S) (sm : s ∈ S) :
    (ctrGroup n S s).card ≤ charge (sourceForest n S 2) s := by
  let T := sourceForest n S 2
  let L := ctrGroup n S s
  have sub : L ⊆ T := fun _ h => mem_of_mem_erase (ctr_member (mem_filter.mp h).1)
  have shifts : s^L.card ∣ ∏ q ∈ L, (q+1) := by
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd (fun _ : ℕ => s) (fun q => q+1)
      (fun _ h => (mem_filter.mp h).2)
  have dv : s^L.card ∣ shiftProduct T :=
    shifts.trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) sub)
  have nz : shiftProduct T ≠ 0 := (prod_pos fun q (_ : q ∈ T) => Nat.succ_pos q).ne'
  exact (((D.repeated s).mp sm).1.pow_dvd_iff_le_factorization nz).mp dv

theorem ctr_group (D : Data n S) (sm : s ∈ S) :
    ctrFactor s (charge (sourceForest n S 2) s) ≤ ∏ q ∈ ctrGroup n S s, cedY q :=
  (ctr_anti D sm (ctr_count D sm)).trans
    (ctr_product D sm (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

#print axioms ctr_uniform
#print axioms ctr_product
#print axioms ctr_count
#print axioms ctr_group

end FiveSeedForest
