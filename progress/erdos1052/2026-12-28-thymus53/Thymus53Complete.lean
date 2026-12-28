import Thymus53NPart04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmxM_root : tmxMPart [] = true :=
  (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.1 (tmxM_join tmxM_bin_00.2.2.2.1 (tmxM_join tmxM_bin_02 (tmxM_join (tmxM_join tmxM_bin_00.2.2.2.2.1 (tmxM_join tmxM_bin_00.2.2.1 (tmxM_join tmxM_bin_01.2 tmxM_bin_00.1))) tmxM_bin_01.1)))))))))))))

theorem tmx_test_M : tmxCheck false tmxM = true :=
  tmx_root (b := false) (z := tmxM) tmxM_same tmxM_root

theorem tmxN_root : tmxNPart [] = true :=
  (tmxN_join tmxN_bin_03.2.2.2.2.2 (tmxN_join tmxN_bin_03.2.2.2.2.1 (tmxN_join tmxN_bin_00.2.2.2.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_02.2.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_03.2.2.2.1 (tmxN_join tmxN_bin_02.2.2.2.1 (tmxN_join tmxN_bin_00.2.2.2.2.2.2.2.2.2.1 (tmxN_join tmxN_bin_00.2.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_01.2.2.2.2.2 (tmxN_join tmxN_bin_02.2.2.2.2.1 (tmxN_join tmxN_bin_00.2.2.2.2.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_00.2.2.2.2.2.2.1 (tmxN_join tmxN_bin_00.2.2.2.2.1 (tmxN_join tmxN_bin_01.2.1 (tmxN_join tmxN_bin_01.2.2.2.1 (tmxN_join (tmxN_join (tmxN_join (tmxN_join tmxN_bin_01.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_04.2.2.2.2.2.2.2 (tmxN_join tmxN_bin_03.2.1 tmxN_bin_00.1)) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) tmxN_bin_02.2.1) (tmxN_join (tmxN_join tmxN_bin_04.2.2.2.2.2.2.1 (tmxN_join (tmxN_join tmxN_bin_04.2.2.2.2.1 (tmxN_join (tmxN_join (tmxN_join tmxN_bin_04.1 (tmxN_join (tmxN_join (tmxN_join (tmxN_join tmxN_bin_03.2.2.1 (tmxN_join (tmxN_join tmxN_bin_04.2.2.2.1 (tmxN_join (tmxN_join (tmxN_join (tmxN_join (tmxN_join (tmxN_join (tmxN_join (tmxN_join (tmxN_join tmxN_bin_03.1 tmxN_bin_01.1) tmxN_bin_00.2.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) tmxN_bin_02.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) tmxN_bin_00.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.1)) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.2.1)) tmxN_bin_01.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.2.1) tmxN_bin_02.2.2.2.2.2.2.2.2.2.1)) tmxN_bin_04.2.2.1) tmxN_bin_02.1)) tmxN_bin_02.2.2.2.2.2.2.2.2.1)) tmxN_bin_04.2.2.2.2.2.1)) tmxN_bin_02.2.2.2.2.2.2.2.1))))) tmxN_bin_02.2.2.2.2.2.2.1)))) tmxN_bin_00.2.1))))) tmxN_bin_00.2.2.2.2.2.2.2.2.2.2)) tmxN_bin_04.2.1))))

theorem tmx_test_N : tmxCheck false tmxN = true :=
  tmx_root (b := false) (z := tmxN) tmxN_same tmxN_root

theorem tmx_ready (b : Bool) : ∀ z ∈ tmxCases b, swxReady b z := by
  cases b
  · change ∀ z ∈ tmxHigh, swxReady false z
    simp only [tmxHigh, List.forall_mem_cons]
    exact ⟨tmx_ready_E, tmx_ready_F, tmx_ready_G, tmx_ready_H, tmx_ready_I, tmx_ready_J, tmx_ready_K, tmx_ready_L, tmx_ready_M, tmx_ready_N, by simp⟩
  · change ∀ z ∈ tmxLow, swxReady true z
    simp only [tmxLow, List.forall_mem_cons]
    exact ⟨tmx_ready_A, tmx_ready_B, tmx_ready_C, tmx_ready_D, by simp⟩

theorem tmx_test (b : Bool) : ∀ z ∈ tmxCases b, tmxCheck b z = true := by
  cases b
  · change ∀ z ∈ tmxHigh, tmxCheck false z = true
    simp only [tmxHigh, List.forall_mem_cons]
    exact ⟨tmx_test_E, tmx_test_F, tmx_test_G, tmx_test_H, tmx_test_I, tmx_test_J, tmx_test_K, tmx_test_L, tmx_test_M, tmx_test_N, by simp⟩
  · change ∀ z ∈ tmxLow, tmxCheck true z = true
    simp only [tmxLow, List.forall_mem_cons]
    exact ⟨tmx_test_A, tmx_test_B, tmx_test_C, tmx_test_D, by simp⟩


variable {n : ℕ} {S : Finset ℕ} {b : Bool}

/-- Four low masks and a single high mask remain at index sixty. -/
theorem tmx_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    h = (tmxKeep b).1 ∧ ∃ A ∈ (tmxKeep b).2, teuCheck h A = true ∧
      A.toFinset ⊆ lotChosen n S ∧ Disjoint A.toFinset (kdnOutside n S b) := by
  intro h
  obtain ⟨M, row, A, pick, ok, sub, dis⟩ := teu_select D large cost ha
  have bits : fmtBits h = 60 := (mlw_index D (scl_equality D large cost).1).2.1.trans at60
  obtain ⟨q, r, _, low, _⟩ := tcx_complete D large cost
  have first : b = true → h.1 ≤ 1 := fun on => (low (ha.mp on)).1
  rcases tmx_rows b (h,M) row bits (sccx_complete D large cost) first q r
      (swx_complete D large cost) A pick ok with ⟨same, hit⟩ | found
  · exact ⟨same, A, hit, ok, sub, dis⟩
  exact (tmx_reject (A := A) D large cost ha dis (tmxCases b)
    (tmx_ready b) (tmx_test b) found).elim

/-- Each branch forces a specific vector and seven common selected keys. -/
theorem tmx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let h := chvVector (sourceForest n S 2) 53
    let F := lotChosen n S
    (n.factorization 11 = 2 → h = (0,6,4,1,2)) ∧
    (n.factorization 11 ≠ 2 → h = (1,6,2,3,1)) ∧
    7 ∈ F ∧ 37 ∈ F ∧ 127 ∈ F ∧ 157 ∈ F ∧ 271 ∈ F ∧ 607 ∈ F ∧ 1087 ∈ F := by
  intro h F
  let low : Bool := decide (n.factorization 11 = 2)
  have ha : low = true ↔ n.factorization 11 = 2 := by simp [low]
  obtain ⟨same, A, pick, _, sub, _⟩ := tmx_select D large cost at60 ha
  obtain ⟨a,c,d,e,f,g,i⟩ := tmx_keys low A pick
  have save (j : ℕ) (m : j ∈ A) : j ∈ F := sub (List.mem_toFinset.mpr m)
  refine ⟨?_, ?_, save _ a, save _ c, save _ d, save _ e, save _ f, save _ g, save _ i⟩
  · intro eq
    rw [ha.mpr eq] at same
    exact same
  intro ne
  have off : low = false := by simp [low, ne]
  rw [off] at same
  exact same

#print axioms tmxM_root
#print axioms tmx_test_M
#print axioms tmxN_root
#print axioms tmx_test_N
#print axioms tmx_ready
#print axioms tmx_test
#print axioms tmx_select
#print axioms tmx_complete

end FiveSeedForest
