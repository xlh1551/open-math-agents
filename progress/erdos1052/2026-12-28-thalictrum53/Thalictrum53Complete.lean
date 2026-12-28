import Thalictrum53DPart03

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem thlC_root : thlCPart [] = true :=
  (thlC_join thlC_bin_00.2.2.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.2.2.2.2.2.2 (thlC_join thlC_bin_01.2.2.1 (thlC_join thlC_bin_01.2.2.2.1 (thlC_join thlC_bin_01.2.2.2.2.1 (thlC_join thlC_bin_01.2.2.2.2.2.1 (thlC_join thlC_bin_01.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.1 (thlC_join (thlC_join thlC_bin_00.2.2.2.2.1 (thlC_join thlC_bin_00.2.2.2.2.2.1 (thlC_join thlC_bin_03 (thlC_join thlC_bin_00.2.2.1 (thlC_join (thlC_join (thlC_join thlC_bin_00.2.1 (thlC_join thlC_bin_02.1 thlC_bin_00.1)) (thlC_join thlC_bin_01.2.1 (thlC_join thlC_bin_01.1 thlC_bin_02.2))) thlC_bin_01.2.2.2.2.2.2.2.1))))) thlC_bin_01.2.2.2.2.2.2.2.2)))))))))))))

theorem thlC_test : paeCheck paePlain 3 false thlC.1 thlC.2 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false paePlain 3 22000))
      (test : P [] = true) : paeCheck paePlain 3 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := thlC.1) (M := thlC.2) thlCPart thlCFinish rfl rfl thlC_root

theorem thlD_root : thlDPart [] = true :=
  (thlD_join thlD_bin_00.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.2.2.1 (thlD_join (thlD_join thlD_bin_00.2.2.2.2.1 (thlD_join thlD_bin_00.2.2.2.1 (thlD_join thlD_bin_00.2.2.1 (thlD_join thlD_bin_03.1 (thlD_join thlD_bin_01.2.2 (thlD_join (thlD_join (thlD_join thlD_bin_00.2.1 (thlD_join thlD_bin_03.2.2.2 (thlD_join thlD_bin_02.2.2 (thlD_join thlD_bin_02.1 thlD_bin_00.1)))) (thlD_join thlD_bin_02.2.1 (thlD_join thlD_bin_03.2.2.1 (thlD_join thlD_bin_01.2.1 (thlD_join thlD_bin_01.1 thlD_bin_03.2.1))))) thlD_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))) thlD_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))

theorem thlD_test : paeCheck paePlain 3 false thlD.1 thlD.2 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false paePlain 3 22000))
      (test : P [] = true) : paeCheck paePlain 3 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := thlD.1) (M := thlD.2) thlDPart thlDFinish rfl rfl thlD_root

theorem thl_checks : ∀ y ∈ thlCases, paeCheck paePlain 3 false y.1 y.2 = true := by
  simp only [thlCases, List.forall_mem_cons]
  exact ⟨thlA_test, thlB_test, thlC_test, thlD_test, by simp⟩

variable {n : ℕ} {S : Finset ℕ}

/-- The two endpoint vectors are excluded throughout the high branch. -/
theorem thl_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    let h := chvVector (sourceForest n S 2) 53
    h ≠ (1,3,6,2,1) ∧ h ≠ (1,7,2,1,2) := by
  intro h
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  obtain ⟨M, row, A, pick, ok, _, dis⟩ := teu_select D large cost ha
  have reject (W : List SliEntry) (found : ∃ y ∈ W, y.1 = h ∧ A ∈ y.2)
      (ready : ∀ y ∈ W, sliReady y)
      (tests : ∀ y ∈ W, paeCheck paePlain 3 false y.1 y.2 = true) : False := by
    obtain ⟨y, mem, same, listed⟩ := found
    have valid : sliReady (h,y.2) := by
      rw [←same]
      exact ready y mem
    have pass : paeCheck paePlain 3 false h y.2 = true := by
      rw [←same]
      exact tests y mem
    exact sli_reject (n := n) (S := S) (A := A) (M := y.2) (more := paePlain) (f := 3)
      D large cost ne listed dis valid pae_plain pass
  have no (pair : h = (1,3,6,2,1) ∨ h = (1,7,2,1,2)) : False :=
    reject thlCases (thl_cover (h,M) row pair A pick ok) thl_ready thl_checks
  exact ⟨fun eq => no (Or.inl eq), fun eq => no (Or.inr eq)⟩

/-- At odd cost thirteen the dyadic index is at least sixty. -/
theorem thl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    60 ≤ kdnM n S := by
  obtain ⟨_, _, lower, _, last⟩ := tcx_complete D large cost
  by_contra! bad
  obtain ⟨ne, pair, _⟩ := last (by omega)
  obtain ⟨left, right⟩ := thl_exclude D large cost ne
  exact pair.elim left right

#print axioms thlC_root
#print axioms thlC_test
#print axioms thlD_root
#print axioms thlD_test
#print axioms thl_checks
#print axioms thl_exclude
#print axioms thl_complete

end FiveSeedForest
