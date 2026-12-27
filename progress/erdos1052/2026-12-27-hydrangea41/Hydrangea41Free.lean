import Hydrangea41Paid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {q n : ℕ} {S L : Finset ℕ}

def hyrLoss : ℚ := 1-1/805306368
def hyrTail : ℚ := hlbY 131071 * (hlbY 524287 * hyrLoss)

theorem hyr_free_form (D : Data n S)
    (h : q ∈ cedFree n S) (miss : q ∉ hyrKeys)
    (a : q ≠ 131071) (b : q ≠ 524287) :
    ∃ v : ℕ, 29 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := ced_form D h
  refine ⟨v, ?_, odd, eq⟩
  by_contra! low
  have cert : ∀ i ∈ List.range 30, i%2 = 1 → 1 < 2^i-1 →
      2^i-1 ∈ hyrFree ∨ 2^i-1 = 131071 ∨ 2^i-1 = 524287 ∨
      ∃ d ∈ [7,23,47,31,233], 2 ≤ d ∧ d < 2^i-1 ∧ d ∣ 2^i-1 := by
    decide +kernel
  have same : 2^v-1 = q := by omega
  have row := cert v (List.mem_range.mpr (by omega)) (Nat.odd_iff.mp odd)
  rw [same] at row
  rcases row pr.one_lt with small|e|e|⟨d, _, two, lt, dv⟩
  · exact miss (mem_union.mpr (Or.inr small))
  · exact a e
  · exact b e
  exact Nat.not_prime_of_dvd_of_lt dv two lt pr

theorem hyr_unit (q : ℕ) : hlbY q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(hlb_unit q).1])

theorem hyr_point (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ hlbY q := by
  rw [hlbY, ←mul_div_assoc, le_div_iff₀ (by positivity : (0:ℚ) < q+1),
    sub_mul, div_mul_cancel₀ _ (by positivity : (q:ℚ)+1 ≠ 0)]
  linarith only [(hlb_unit q).2]

theorem hyr_deficit (pr : ∀ q ∈ L, 1 < q) :
    1-2*(∑ q ∈ L, (1:ℚ)/(q+1)) ≤ ∏ q ∈ L, hlbY q := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L ne ih =>
    have nn (r : ℕ) (h : r ∈ L) : 0 ≤ hlbY r :=
      (hlb_y_pos (pr r (mem_insert_of_mem h))).le
    have prior := ih (fun r h => pr r (mem_insert_of_mem h))
    have bound : (∏ r ∈ L, hlbY r) ≤ 1 :=
      prod_le_one nn (fun r _ => hyr_unit r)
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*((1:ℚ)/(q+1)))
    have weight := mul_le_mul_of_nonneg_right (hyr_point q) (prod_nonneg nn)
    rw [sum_insert ne, prod_insert ne]
    linarith only [prior, step, weight]

theorem hyr_series (D : Data n S)
    (sub : L ⊆ cedFree n S) (miss : ∀ q ∈ L, q ∉ hyrKeys)
    (a : 131071 ∉ L) (b : 524287 ∉ L) :
    hyrLoss ≤ ∏ q ∈ L, hlbY q := by
  have series := aub_series (L := L) (b := 29) ⟨14, rfl⟩ (fun q h =>
    hyr_free_form D (sub h) (miss q h) (fun e => a (e ▸ h)) (fun e => b (e ▸ h)))
  apply le_trans _ (hyr_deficit (fun _ h => (ced_form D (sub h)).1.one_lt))
  unfold hyrLoss
  linarith only [series]

#print axioms hyr_free_form
#print axioms hyr_unit
#print axioms hyr_point
#print axioms hyr_deficit
#print axioms hyr_series

end FiveSeedForest
