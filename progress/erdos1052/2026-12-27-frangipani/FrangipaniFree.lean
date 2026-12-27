import FrangipaniPaid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (m : EybMode) {q n : ℕ} {S L : Finset ℕ}

def fgpLoss : ℚ := 1-1/805306368
def fgpTail (m : EybMode) : ℚ := eybY m 131071 * (eybY m 524287 * fgpLoss)

theorem fgp_free_form (D : Data n S) (bad : ¬4 ∣ n.factorization 11)
    (h : q ∈ cedFree n S) (miss : q ∉ fgpKeys)
    (a : q ≠ 131071) (b : q ≠ 524287) :
    ∃ v : ℕ, 29 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := ced_form D h
  refine ⟨v, ?_, odd, eq⟩
  by_contra! low
  have cert : ∀ i ∈ List.range 30, i%2 = 1 → 1 < 2^i-1 →
      2^i-1 ∈ fgpFree ∨ 2^i-1 = 31 ∨ 2^i-1 = 131071 ∨ 2^i-1 = 524287 ∨
      ∃ d ∈ [7,23,47,31,233], 2 ≤ d ∧ d < 2^i-1 ∧ d ∣ 2^i-1 := by
    decide +kernel
  have same : 2^v-1 = q := by omega
  have row := cert v (List.mem_range.mpr (by omega)) (Nat.odd_iff.mp odd)
  rw [same] at row
  rcases row pr.one_lt with small|e|e|e|⟨d, _, two, lt, dv⟩
  · exact miss (mem_union.mpr (Or.inr small))
  · exact ced_miss h (e.symm ▸ (ctn_chain D bad).2.2.1)
  · exact a e
  · exact b e
  exact Nat.not_prime_of_dvd_of_lt dv two lt pr

theorem fgp_unit (q : ℕ) : eybY m q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(eyb_unit m q).1])

theorem fgp_point (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ eybY m q := by
  rw [eybY, ←mul_div_assoc, le_div_iff₀ (by positivity : (0:ℚ) < q+1),
    sub_mul, div_mul_cancel₀ _ (by positivity : (q:ℚ)+1 ≠ 0)]
  linarith only [(eyb_unit m q).2]

theorem fgp_deficit (pr : ∀ q ∈ L, 1 < q) :
    1-2*(∑ q ∈ L, (1:ℚ)/(q+1)) ≤ ∏ q ∈ L, eybY m q := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L ne ih =>
    have nn (r : ℕ) (h : r ∈ L) : 0 ≤ eybY m r :=
      (eyb_y_pos m (pr r (mem_insert_of_mem h))).le
    have prior := ih (fun r h => pr r (mem_insert_of_mem h))
    have bound : (∏ r ∈ L, eybY m r) ≤ 1 :=
      prod_le_one nn (fun r _ => fgp_unit m r)
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*((1:ℚ)/(q+1)))
    have weight := mul_le_mul_of_nonneg_right (fgp_point m q) (prod_nonneg nn)
    rw [sum_insert ne, prod_insert ne]
    linarith only [prior, step, weight]

theorem fgp_series (D : Data n S) (bad : ¬4 ∣ n.factorization 11)
    (sub : L ⊆ cedFree n S) (miss : ∀ q ∈ L, q ∉ fgpKeys)
    (a : 131071 ∉ L) (b : 524287 ∉ L) :
    fgpLoss ≤ ∏ q ∈ L, eybY m q := by
  have series := aub_series (L := L) (b := 29) ⟨14, rfl⟩ (fun q h =>
    fgp_free_form D bad (sub h) (miss q h) (fun e => a (e ▸ h)) (fun e => b (e ▸ h)))
  apply le_trans _ (fgp_deficit m (fun _ h => (ced_form D (sub h)).1.one_lt))
  unfold fgpLoss
  linarith only [series]

#print axioms fgp_free_form
#print axioms fgp_unit
#print axioms fgp_point
#print axioms fgp_deficit
#print axioms fgp_series

end FiveSeedForest
