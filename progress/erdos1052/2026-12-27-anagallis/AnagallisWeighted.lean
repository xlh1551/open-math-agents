import AnagallisCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def angWeight (d : ℕ) : ℚ := ((angRoots d).card:ℚ)/d

theorem ang_shell (m : ℕ) (mp : 0<m) :
    ∑ d∈(angGood (2*m)).filter (fun d => ¬d≤m),angWeight d ≤ 18 := by
  let S := (angGood (2*m)).filter (fun d => ¬d≤m)
  have count : (∑ d∈S,(angRoots d).card) ≤ 9*(2*m) :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (ang_count (2*m))
  have bound : (∑ d∈S,((angRoots d).card:ℚ)) ≤ 9*(2*m:ℚ) := by exact_mod_cast count
  have pos : (0:ℚ)<m := by exact_mod_cast mp
  calc
    _ ≤ ∑ d∈S,((angRoots d).card:ℚ)/m := by
      apply sum_le_sum
      intro d hd
      have h : m<d := lt_of_not_ge (mem_filter.mp hd).2
      exact div_le_div_of_nonneg_left (by positivity) pos (by exact_mod_cast h.le)
    _ = (∑ d∈S,((angRoots d).card:ℚ))/m := (Finset.sum_div _ _ _).symm
    _ ≤ 18 := (div_le_iff₀ pos).mpr (by linarith only [bound])

theorem ang_weighted (s : ℕ) :
    (∑ d∈angGood (2^s),((angRoots d).card:ℚ)/d) ≤ 9*(1+2*(s:ℚ)) := by
  change (∑ d∈angGood (2^s),angWeight d) ≤ _
  induction s with
  | zero =>
    have eq : angGood 1={1} := by simp [angGood]
    have h := ang_count 1
    rw [eq,sum_singleton] at h
    rw [pow_zero,eq,sum_singleton,angWeight,Nat.cast_one,div_one]
    norm_num
    exact_mod_cast h
  | succ s ih =>
    have split : (angGood (2*2^s)).filter (fun d => d≤2^s) = angGood (2^s) := by
      ext d
      simp only [angGood,mem_filter,mem_Icc]
      have h : 2^s≤2*(2:ℕ)^s := by omega
      exact ⟨fun a => ⟨⟨a.1.1.1,a.2⟩,a.1.2⟩,
        fun a => ⟨⟨⟨a.1.1,a.1.2.trans h⟩,a.2⟩,a.1.2⟩⟩
    rw [pow_succ',←sum_filter_add_sum_filter_not _ (fun d => d≤2^s),split,Nat.cast_succ]
    linarith only [ih,ang_shell (2^s) (by positivity)]

#print axioms ang_shell
#print axioms ang_weighted

end FiveSeedForest
