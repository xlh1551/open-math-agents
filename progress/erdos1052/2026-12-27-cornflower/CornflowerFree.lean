import CornflowerTerminals

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a : Bool}

theorem cfl_large (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cflLeaves n S a) (h7 : q ≠ 7) (h31 : q ≠ 31)
    (h127 : q ≠ 127) (h8191 : q ≠ 8191) :
    ∃ v : ℕ, 13 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := cfl_form D ha h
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

/-- Assess each outside free terminal at its binary rate, including 7. -/
theorem cfl_transfer (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cflFree n S a) : cdrY false q ≤ cdrFactor true q := by
  by_cases small : q ∈ ([7,31,127,8191] : List ℕ)
  · exact cdr_free small
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at small
  obtain ⟨h7, h31, h127, h8191⟩ := small
  obtain ⟨v, big, _, eq⟩ := cfl_large D ha (mem_union.mpr (Or.inr h)) h7 h31 h127 h8191
  have high : 8192 < q+1 := by
    rw [eq]
    exact lt_of_lt_of_le (by decide : 8192 < 2^14) (Nat.pow_le_pow_right (by decide : 0 < 2) big)
  have qm := (mem_filter.mp (mem_filter.mp h).1).1
  have res := (ced_spec D (cnf_sub D a qm)).2
  exact (cdr_y_le false q).trans (cdr_tail res high)

theorem cfl_union (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    (∏ q ∈ cflLeaves n S a, cdrY false q) ≤
      (∏ q ∈ cedFree n S, cdrY false q) * (∏ q ∈ cflFree n S a, cdrFactor true q) := by
  have nn (q : ℕ) (h : q ∈ cflLeaves n S a) : 0 ≤ cdrY false q :=
    (cdr_y_pos false (cfl_form D ha h).1.one_lt).le
  unfold cflLeaves
  rw [prod_union (cfl_free_disjoint n S a)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun q h => nn q (mem_union.mpr (Or.inr h))) (fun _ h => cfl_transfer D ha h))
    (prod_nonneg fun q h => nn q (mem_union.mpr (Or.inl h)))

#print axioms cfl_large
#print axioms cfl_transfer
#print axioms cfl_union

end FiveSeedForest
