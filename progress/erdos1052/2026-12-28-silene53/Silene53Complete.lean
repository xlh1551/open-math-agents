import Silene53Part4

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sli_root : sliPart [] = true :=
  (sli_join sli_bin_0.2.2.2.2.2.2.2.1 (sli_join sli_bin_0.2.2.2.2.2.2.2.2 (sli_join sli_bin_1.2.2.2.2.1 (sli_join sli_bin_1.2.2.2.2.2.1 (sli_join sli_bin_1.2.2.2.2.2.2.1 (sli_join sli_bin_1.2.2.2.2.2.2.2.1 (sli_join sli_bin_1.2.2.2.2.2.2.2.2.1 (sli_join sli_bin_1.2.2.2.2.2.2.2.2.2.1 (sli_join sli_bin_0.2.2.2.2.2.2.1 (sli_join sli_bin_0.2.2.2.1 (sli_join sli_bin_1.2.2.2.1 (sli_join sli_bin_0.2.2.2.2.2.1 (sli_join (sli_join sli_bin_0.2.2.2.2.1 (sli_join sli_bin_1.2.2.1 (sli_join sli_bin_2.1 (sli_join sli_bin_0.2.2.1 (sli_join (sli_join (sli_join (sli_join sli_bin_3.2 (sli_join sli_bin_1.2.1 (sli_join sli_bin_0.2.1 (sli_join (sli_join (sli_join sli_bin_4.1 (sli_join (sli_join (sli_join sli_bin_4.2 sli_bin_1.1) sli_bin_1.2.2.2.2.2.2.2.2.2.2.1) sli_bin_1.2.2.2.2.2.2.2.2.2.2.2.1)) sli_bin_2.2) sli_bin_3.1)))) sli_bin_0.1) sli_bin_1.2.2.2.2.2.2.2.2.2.2.2.2.1) sli_bin_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))) sli_bin_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))))

theorem sli_c : paeCheck paePlain 2 false sliC.1 sliC.2 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false paePlain 2 22000))
      (test : P [] = true) : paeCheck paePlain 2 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := sliC.1) (M := sliC.2) sliPart sliFinish rfl rfl sli_root

theorem sli_checks : ∀ z ∈ sliCases, paeCheck paePlain 2 false z.1 z.2 = true := by
  simp only [sliCases, List.forall_mem_cons]
  exact ⟨sli_a, sli_b, sli_c, sli_d, sli_e, sli_f, sli_g, sli_h, sli_i, by simp⟩

/-- Cost thirteen leaves at most three charges at 11. -/
theorem sli_complete {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (cost : oddCost S (sourceForest n S 2) = 13) :
    charge (sourceForest n S 2) 11 ≤ 3 := by
  apply le_of_not_gt
  intro bad
  have four : 4 ≤ charge (sourceForest n S 2) 11 := Nat.succ_le_of_lt bad
  have ne : n.factorization 11 ≠ 2 := (snn_tail D large cost four).1
  have cap : charge (sourceForest n S 2) 11 ≤ 13 :=
    (snn_complete D large cost).trans (by decide : 5 ≤ 13)
  let h := chvVector (sourceForest n S 2) 53
  have discardGroup (G W : List SliEntry)
      (actual : ∃ M, (h,M) ∈ G ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
        Disjoint A.toFinset (kdnOutside n S false))
      (cover : ∀ z ∈ G, 4 ≤ z.1.1 → ∀ A ∈ z.2,
        ∃ y ∈ W, y.1 = z.1 ∧ ∃ B ∈ y.2, ∀ q ∈ B, q ∈ A)
      (ready : ∀ z ∈ W, sliReady z)
      (checks : ∀ z ∈ W, paeCheck paePlain 2 false z.1 z.2 = true) : False := by
    obtain ⟨M, hit, A, pick, _, dis⟩ := actual
    have lower : 4 ≤ h.1 := four
    obtain ⟨y, mem, same, B, listed, keep⟩ := cover (h,M) hit lower A pick
    have eq : y.1 = h := same
    have sub : B.toFinset ⊆ A.toFinset :=
      fun _ m => List.mem_toFinset.mpr (keep _ (List.mem_toFinset.mp m))
    have disB : Disjoint B.toFinset (kdnOutside n S false) := dis.mono_left sub
    have ok : sliReady (h,y.2) := by
      rw [←eq]
      exact ready y mem
    have test : paeCheck paePlain 2 false h y.2 = true := by
      rw [←eq]
      exact checks y mem
    exact sli_reject (A := B) (M := y.2) (more := paePlain) (f := 2)
      D large cost ne listed disB ok pae_plain test
  exact discardGroup sgoHighGroups sliCases
    (snn_band D large cost ne snn_cover snn_tests four cap) sli_cover sli_ready sli_checks

#print axioms sli_root
#print axioms sli_c
#print axioms sli_checks
#print axioms sli_complete

end FiveSeedForest
