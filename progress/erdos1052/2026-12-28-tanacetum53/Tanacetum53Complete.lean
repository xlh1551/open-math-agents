import Tanacetum53Run4

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem tcx_ready (b : Bool) : ∀ z ∈ tcxCases b, swxReady b z := by
  cases b
  · change ∀ z ∈ tcxHigh, swxReady false z
    simp only [tcxHigh, List.forall_mem_cons]
    exact ⟨tcx_ready_H45, tcx_ready_H71, tcx_ready_H48, tcx_ready_H61, by simp⟩
  · change ∀ z ∈ tcxLow, swxReady true z
    simp only [tcxLow, List.forall_mem_cons]
    exact ⟨tcx_ready_L00, tcx_ready_L14, tcx_ready_L26, tcx_ready_L27, tcx_ready_L48, tcx_ready_L49, tcx_ready_L50, tcx_ready_L51, tcx_ready_L52, tcx_ready_L24, tcx_ready_L47, tcx_ready_L43, tcx_ready_L46, by simp⟩

theorem tcx_test (b : Bool) : ∀ z ∈ tcxCases b, swxCheck b z = true := by
  cases b
  · change ∀ z ∈ tcxHigh, swxCheck false z = true
    simp only [tcxHigh, List.forall_mem_cons]
    exact ⟨tcx_test_H45, tcx_test_H71, tcx_test_H48, tcx_test_H61, by simp⟩
  · change ∀ z ∈ tcxLow, swxCheck true z = true
    simp only [tcxLow, List.forall_mem_cons]
    exact ⟨tcx_test_L00, tcx_test_L14, tcx_test_L26, tcx_test_L27, tcx_test_L48, tcx_test_L49, tcx_test_L50, tcx_test_L51, tcx_test_L52, tcx_test_L24, tcx_test_L47, tcx_test_L43, tcx_test_L46, by simp⟩

/-- The remaining index begins at 60 on low and 59 on high.
At the lower endpoint the original mask forces six common keys. -/
theorem tcx_complete {n : ℕ} {S : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    let T := sourceForest n S 2
    let h := chvVector T 53
    let F := lotChosen n S
    charge T 17 ≤ 7 ∧ charge T 19 ≤ 6 ∧ 59 ≤ kdnM n S ∧
    (n.factorization 11 = 2 → charge T 11 ≤ 1 ∧ 60 ≤ kdnM n S) ∧
    (kdnM n S = 59 → n.factorization 11 ≠ 2 ∧
      (h = (1,3,6,2,1) ∨ h = (1,7,2,1,2)) ∧
      7 ∈ F ∧ 31 ∈ F ∧ 43 ∈ F ∧ 67 ∈ F ∧ 157 ∈ F ∧ 607 ∈ F) := by
  intro T h F
  let b : Bool := decide (n.factorization 11 = 2)
  have ha : b = true ↔ n.factorization 11 = 2 := by simp [b]
  obtain ⟨M, hit, keep, A, pick, sub, _⟩ :=
    swx_select D large cost ha (tcxCases b) (tcx_ready b) (tcx_test b)
  have bits : fmtBits h = kdnM n S := (mlw_index D (scl_equality D large cost).1).2.1
  have start : fmtBits h = 57 → b = true :=
    fun eq => ha.mpr ((sprx_endpoints D large cost).1 (bits.symm.trans eq)).1
  obtain ⟨q, r, lower, low, last⟩ :=
    tcx_rows b (h,M) hit (sccx_complete D large cost) (swx_complete D large cost) start keep
  rw [←bits]
  refine ⟨q, r, lower, fun eq => low (ha.mpr eq), ?_⟩
  intro at59
  obtain ⟨off, pair, all⟩ := last at59
  obtain ⟨k7,k31,k43,k67,k157,k607⟩ := all A pick
  have save (j : ℕ) (m : j ∈ A) : j ∈ F := sub (List.mem_toFinset.mpr m)
  have ne : n.factorization 11 ≠ 2 :=
    fun eq => Bool.false_ne_true (off.symm.trans (ha.mpr eq))
  exact ⟨ne, pair, save _ k7, save _ k31, save _ k43, save _ k67, save _ k157, save _ k607⟩

#print axioms tcx_ready
#print axioms tcx_test
#print axioms tcx_complete

end FiveSeedForest
