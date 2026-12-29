import Watercress53Lower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {s a b m c k : ℕ}

def wcrHi (s a b k : ℕ) : ℕ := 2*(k+2)*a*s / (a*s-(s+1)*b) + 1

theorem wcr_upper (sp : 0 < s) (bp : 0 < b)
    (gap : (s+1)*b < a*s) (mp : 1 ≤ m) (ck : c ≤ k)
    (le : ((a:ℚ)/b - (s+1:ℚ)/s) * (m-1) ≤ 2 * (c+2:ℚ) * ((a:ℚ)/b)) :
    m ≤ wcrHi s a b k := by
  have rhs : ((a:ℚ)/b - (s+1:ℚ)/s) * (m-1) ≤ 2 * (k+2:ℚ) * ((a:ℚ)/b) := by
    have ck' : (c:ℚ) ≤ k := by exact_mod_cast ck
    exact le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add ck' le_rfl) (by norm_num)) (by positivity))
  have bound : (m-1) * (a*s-(s+1)*b) ≤ 2*(k+2)*a*s := by
    have scaled : ((m:ℚ)-1) * ((a:ℚ)*s - (s+1:ℚ)*b) ≤ 2*(k+2:ℚ)*a*s := by
      field_simp at rhs
      linarith only [rhs]
    have h : ((↑(m-1:ℕ)):ℚ) * ↑(a*s-(s+1)*b:ℕ) ≤ 2*(k+2:ℚ)*a*s := by
      rw [Nat.cast_sub mp, Nat.cast_sub gap.le]
      push_cast
      exact scaled
    exact_mod_cast h
  have h := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt gap)).mpr bound
  unfold wcrHi
  omega

#print axioms wcr_upper

end FiveSeedForest
