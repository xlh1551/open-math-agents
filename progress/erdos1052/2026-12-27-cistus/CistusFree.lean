import CistusTerminals

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a : Bool}

theorem cis_large (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (h : q ∈ cisLeaves n S a) (h7 : q ≠ 7) (h31 : q ≠ 31)
    (h127 : q ≠ 127) (h8191 : q ≠ 8191) :
    ∃ v : ℕ, 13 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := cis_form D ha h
  refine ⟨v, ?_, odd, eq⟩
  by_contra! low
  have vo := Nat.odd_iff.mp odd
  have cases : v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 9 ∨ v = 11 ∨ v = 13 := by omega
  have lo := pr.two_le
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · rw [show q = 511 by omega] at pr
    norm_num at pr
  · rw [show q = 2047 by omega] at pr
    norm_num at pr
  omega

theorem cis_compare (lo : 1 < q) (le : chrScale true q ≤ chrScale false q) :
    chrY false q ≤ cinFactor q := by
  unfold cinFactor
  split_ifs with h
  · rw [h]
  have c : chrC true q ≤ chrC false q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  have step : chrY false q ≤ chrY true q :=
    div_le_div_of_nonneg_right (sub_le_sub_left c _) (by positivity)
  exact step.trans (le_mul_of_one_le_left (chr_y_pos true lo).le (one_le_pow₀ (chr_rate true)))

-- Every free terminal on the outside can be assessed at the binary rate.
-- At 7 the adjustment for the 17 exception has already been made.
theorem cis_transfer (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (h : q ∈ cisFree n S a) : chrY false q ≤ cinFactor q := by
  have qm := (mem_filter.mp (mem_filter.mp h).1).1
  obtain ⟨pr, res⟩ := ced_spec D (cin_sub D a qm)
  by_cases h7 : q = 7
  · rw [h7, cinFactor, if_pos rfl]
  by_cases h31 : q = 31
  · exact cis_compare pr.one_lt (by rw [h31]; decide)
  by_cases h127 : q = 127
  · exact cis_compare pr.one_lt (by rw [h127]; decide)
  have high : 8192 ≤ q+1 := by
    by_cases last : q = 8191
    · omega
    obtain ⟨v, big, _, eq⟩ := cis_large D ha (mem_union.mpr (Or.inr h)) h7 h31 h127 last
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) big.le
  rw [cinFactor, if_neg h7]
  exact (chr_y_le false q).trans (chr_tail res high)

theorem cis_union (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    (∏ q ∈ cisLeaves n S a, chrY false q) ≤
      (∏ q ∈ cedFree n S, chrY false q) * (∏ q ∈ cisFree n S a, cinFactor q) := by
  have nn (q : ℕ) (h : q ∈ cisLeaves n S a) : 0 ≤ chrY false q :=
    (chr_y_pos false (cis_form D ha h).1.one_lt).le
  unfold cisLeaves
  rw [prod_union (cis_free_disjoint n S a)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun q h => nn q (mem_union.mpr (Or.inr h))) (fun _ h => cis_transfer D ha h))
    (prod_nonneg fun q h => nn q (mem_union.mpr (Or.inl h)))

#print axioms cis_large
#print axioms cis_compare
#print axioms cis_transfer
#print axioms cis_union

end FiveSeedForest
