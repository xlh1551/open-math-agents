import CelosiaTerminals

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ}

theorem ced_prime (D : Data n S) (h : q ∈ cedFree n S) : q.Prime :=
  (ced_form D h).1

theorem ced_loss (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ cedY q := by
  have eq : 1-2*((1:ℚ)/(q+1)) = ((q:ℚ)-1)/(q+1) := by field_simp; ring
  rw [eq, cedY]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (ced_unit q).2 _) (by positivity)

theorem ced_deficit (D : Data n S) (sub : L ⊆ cedFree n S) :
    1-2*(∑ q ∈ L, (1:ℚ)/(q+1)) ≤ ∏ q ∈ L, cedY q := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L ne ih =>
    obtain ⟨qm, rest⟩ := insert_subset_iff.mp sub
    have prior := ih rest
    have nn : 0 ≤ ∏ r ∈ L, cedY r :=
      prod_nonneg fun _ h => ced_nonneg (ced_prime D (rest h)).one_lt
    have bound : (∏ r ∈ L, cedY r) ≤ 1 :=
      prod_le_one (fun _ h => ced_nonneg (ced_prime D (rest h)).one_lt) (fun r _ => ced_one r)
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*((1:ℚ)/(q+1)))
    have weight := mul_le_mul_of_nonneg_right (ced_loss q) nn
    rw [sum_insert ne, prod_insert ne]
    linarith only [prior, step, weight]

theorem ced_tail (D : Data n S) (sub : L ⊆ cedFree n S)
    (seven : 7 ∉ L) (thirty : 31 ∉ L) (top : 127 ∉ L) :
    (3071:ℚ)/3072 ≤ ∏ q ∈ L, cedY q := by
  have series := aub_series (L:=L) (b:=11) ⟨5, rfl⟩ (fun q h =>
    ced_large D (sub h) (fun e => seven (e ▸ h))
      (fun e => thirty (e ▸ h)) (fun e => top (e ▸ h)))
  apply le_trans _ (ced_deficit D sub)
  linarith only [series]

-- Removing one of the explicit primes costs at most a factor Y(q).
-- When the prime is outside the binary forest, this factor can be one.
theorem ced_remove {a z : ℚ} (D : Data n S) (sub : L ⊆ cedFree n S)
    (nn : 0 ≤ z) (le : z ≤ 1) (hit : q ∈ L → z ≤ cedY q)
    (rest : a ≤ ∏ p ∈ L.erase q, cedY p) :
    z*a ≤ ∏ p ∈ L, cedY p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest nn)
  have pos : 0 ≤ ∏ p ∈ L.erase q, cedY p :=
    prod_nonneg fun _ h => ced_nonneg (ced_prime D (sub (mem_of_mem_erase h))).one_lt
  by_cases h : q ∈ L
  · have step := mul_le_mul_of_nonneg_right (hit h) pos
    rwa [mul_prod_erase L cedY h] at step
  have step := mul_le_mul_of_nonneg_right le pos
  rw [one_mul, erase_eq_of_notMem h] at step
  rw [erase_eq_of_notMem h]
  exact step

#print axioms ced_prime
#print axioms ced_loss
#print axioms ced_deficit
#print axioms ced_tail
#print axioms ced_remove

end FiveSeedForest
