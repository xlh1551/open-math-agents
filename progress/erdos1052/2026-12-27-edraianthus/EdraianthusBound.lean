import EcliptaSearch
import EcliptaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Each table entry stores 38 lower bounds in base 10^9, one per
remaining budget. The actual value divides each digit by 10^8. -/
def edwCell (zs : List ℕ) (d : ℕ) : ℕ := zs.headD 0 / 1000000000^d % 1000000000

def edwVal (zs : List ℕ) (d : ℕ) : ℚ := (edwCell zs d:ℚ)/100000000

def edwTable : List EclRow → List ℕ → Bool
  | [], zs =>
    decide (∀ d ∈ List.range 38, edwCell zs d * 58001^d ≤ 100000000 * 58000^d)
  | (p,c,_) :: ps, zs =>
    edwTable ps zs.tail && decide (∀ d ∈ List.range 38,
      edwCell zs d ≤ edwCell zs.tail d ∧
      (c ≤ d → edwCell zs d * (p+1) ≤ p * edwCell zs.tail (d-c)))

variable {ps : List EclRow} {zs : List ℕ} {a : EclRow} {p c d : ℕ}

theorem edw_tail (ok : edwTable (a::ps) zs = true) : edwTable ps zs.tail = true := by
  obtain ⟨p,c,C⟩ := a
  rw [edwTable, Bool.and_eq_true] at ok
  exact ok.1

theorem edw_base (h : edwCell zs d * 58001^d ≤ 100000000 * 58000^d) :
    edwVal zs d ≤ (58000/58001)^d := by
  rw [edwVal, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (100000000:ℚ)]
  exact_mod_cast h

theorem edw_step (h : edwCell zs d * (p+1) ≤ p * edwCell zs.tail (d-c)) :
    edwVal zs d ≤ (p:ℚ)/(p+1) * edwVal zs.tail (d-c) := by
  unfold edwVal
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- A certified lower bound on the cost-constrained suffix is sufficient
for pruning, independently of the method used to generate the table. -/
theorem edw_bound (ok : edwTable ps zs = true) (small : d ≤ 37) :
    edwVal zs d ≤ ecpSuffix (eclCosts ps) d := by
  induction ps generalizing zs d with
  | nil =>
    rw [edwTable, decide_eq_true_eq] at ok
    exact edw_base (ok d (List.mem_range.mpr (Nat.succ_le_succ small)))
  | cons a ps ih =>
    obtain ⟨p,c,C⟩ := a
    have tail := edw_tail ok
    rw [edwTable, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨skip, take⟩ := ok.2 d (List.mem_range.mpr (Nat.succ_le_succ small))
    have first : edwVal zs d ≤ ecpSuffix (eclCosts ps) d := by
      apply le_trans _ (ih tail small)
      unfold edwVal
      exact div_le_div_of_nonneg_right (by exact_mod_cast skip) (by positivity)
    change edwVal zs d ≤ ecpSuffix ((p,c) :: eclCosts ps) d
    rw [ecpSuffix]
    split_ifs with le
    · apply le_min first
      exact (edw_step (take le)).trans (mul_le_mul_of_nonneg_left
        (ih tail ((Nat.sub_le d c).trans small)) (by positivity))
    exact first

#print axioms edw_tail
#print axioms edw_base
#print axioms edw_step
#print axioms edw_bound

end FiveSeedForest
