import Azalea53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem axj_cube : axjTable 2 := by
  unfold axjTable
  intro s sm
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms axj_cube

theorem axj_fourth : axjTable 3 := by
  unfold axjTable
  intro s sm
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms axj_fourth

theorem axj_fifth : axjTable 4 := by
  unfold axjTable
  intro s sm
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms axj_fifth

variable {s t k j p : ℕ}

theorem axj_exclude (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (km : k ∈ axjPrimes s t j) (pm : p ∈ crlLabels 53) (pr : k.Prime)
    (small : k^(j+1) < 2^18) (low : 1 ≤ j) (high : j < 5) :
    ¬p^7 ∣ (s^(2^t))^(k^(j+1)) + (s^(2^t))^(k^j) + 2 := by
  have table : axjTable j := by
    interval_cases j
    · exact axj_square
    · exact axj_cube
    · exact axj_fourth
    · exact axj_fifth
  intro dv
  let x := angResidue s (p^7) t
  have rep : x ≡ s^(2^t) [MOD p^7] := by
    dsimp only [x]
    rw [ang_residue]
    exact Nat.mod_modEq _ _
  have congr (i : ℕ) (hi : i ≤ j+1) :
      axpPow x (p^7) 18 (k^i) ≡ (s^(2^t))^(k^i) [MOD p^7] := by
    rw [axp_pow x (p^7) 18 _ ((Nat.pow_le_pow_right pr.pos hi).trans_lt small)]
    exact (Nat.mod_modEq _ _).trans (rep.pow _)
  have hit := (((congr (j+1) le_rfl).add (congr j (Nat.le_succ j))).add_right 2).trans
    (Nat.modEq_zero_iff_dvd.mpr dv)
  apply table s sm t tm k km p pm
  exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hit)

#print axioms axj_exclude

end FiveSeedForest
