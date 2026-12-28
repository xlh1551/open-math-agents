import Stipa53Part12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stpa_root : stpaPart [] = true :=
  (stpa_join stpa_bin_01.2.2.2.2.2.2.2.2.1 (stpa_join stpa_bin_01.2.2.2.2.2.2.2.1 (stpa_join (stpa_join stpa_bin_02.2.2.2.2.1 (stpa_join (stpa_join stpa_bin_09.2 (stpa_join (stpa_join stpa_bin_01.2.2.2.2.2.1 (stpa_join stpa_bin_00.2.2.2.2.2.1 (stpa_join stpa_bin_01.2.2.2.2.2.2.1 (stpa_join (stpa_join stpa_bin_00.2.2.2.2.1 (stpa_join (stpa_join stpa_bin_08.2.1 (stpa_join (stpa_join stpa_bin_00.2.2.1 (stpa_join stpa_bin_01.2.2.2.2.1 (stpa_join (stpa_join stpa_bin_03.2.2.1 (stpa_join (stpa_join stpa_bin_05.2.2.1 (stpa_join (stpa_join (stpa_join stpa_bin_02.2.2.1 (stpa_join stpa_bin_12.1 stpa_bin_00.1)) stpa_bin_00.2.2.2.2.2.2.1) stpa_bin_00.2.2.2.2.2.2.2)) stpa_bin_01.2.2.2.2.2.2.2.2.2.1)) stpa_bin_01.2.2.2.2.2.2.2.2.2.2.1))) stpa_bin_01.2.2.2.2.2.2.2.2.2.2.2)) (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_00.2.2.2.1 (stpa_join stpa_bin_05.2.2.2 (stpa_join stpa_bin_01.2.2.1 (stpa_join (stpa_join stpa_bin_12.2.2.2.2.2 (stpa_join (stpa_join (stpa_join stpa_bin_10.2.2.1 (stpa_join stpa_bin_07.1 (stpa_join (stpa_join stpa_bin_08.2.2 (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_04.2 (stpa_join stpa_bin_11.1 (stpa_join stpa_bin_02.2.1 (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_10.1 (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_09.1 (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_06.2.1 stpa_bin_01.1) stpa_bin_02.2.2.2.2.2.1) stpa_bin_12.2.1) stpa_bin_02.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.1)) stpa_bin_02.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.1)) stpa_bin_08.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_03.1 stpa_bin_06.1) stpa_bin_12.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))) (stpa_join stpa_bin_07.2 (stpa_join stpa_bin_10.2.1 (stpa_join stpa_bin_12.2.2.1 (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_04.1 stpa_bin_11.2.1) stpa_bin_01.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_02.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) stpa_bin_12.2.2.2.2.1))))) stpa_bin_03.2.2.2.1) stpa_bin_03.2.2.2.2.1)) (stpa_join stpa_bin_00.2.1 (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_03.2.1 (stpa_join stpa_bin_10.2.2.2 (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join (stpa_join stpa_bin_11.2.2 stpa_bin_02.1) stpa_bin_05.2.1) stpa_bin_03.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.1) stpa_bin_05.1))) stpa_bin_03.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.1))))) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))) stpa_bin_03.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) stpa_bin_01.2.2.2.1)) stpa_bin_06.2.2)))

theorem stpa_test : paeCheck paePlain 3 false stpaVector sgoHigh78 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false paePlain 3 22000))
      (test : P [] = true) : paeCheck paePlain 3 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := stpaVector) (M := sgoHigh78) stpaPart stpaFinish rfl rfl stpa_root

theorem stpa_unique : ∀ z ∈ sgoHighGroups, z.1 = stpaVector → z.2 = sgoHigh78 := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

theorem stpa_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    chvVector (sourceForest n S 2) 53 ≠ stpaVector :=
  stlr_apply (v := stpaVector) (M := sgoHigh78) (more := paePlain) (f := 3)
    D large cost ne stpa_unique stpa_ready pae_plain stpa_test

def stpaLast : ChvVector := (3,3,4,1,2)

theorem stpa_remaining : ∀ t ∈ stlrLast, t.1 ≠ stpaVector →
    t.1 = stpaLast ∧ t.2 = 58 := by
  decide +kernel

theorem stpa_keys : ∀ z ∈ sgoHighGroups, z.1 = stpaLast →
    ∀ A ∈ z.2, 7 ∈ A ∧ 31 ∈ A ∧ 37 ∈ A ∧ 43 ∈ A ∧ 67 ∈ A := by
  decide +kernel

/-- The remaining charge-three case forces the index, vector and five
specific selected keys. -/
theorem stpa_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    let F := lotChosen n S
    chvVector (sourceForest n S 2) 53 = stpaLast ∧ kdnM n S = 58 ∧
      7 ∈ F ∧ 31 ∈ F ∧ 37 ∈ F ∧ 43 ∈ F ∧ 67 ∈ F := by
  have ne := stlr_ne D large cost three
  obtain ⟨vector, index⟩ := stpa_remaining _ (stlr_complete D large cost three).2.2
    (stpa_exclude D large cost ne)
  obtain ⟨_, _, M, hit, A, pick, sub, _⟩ := sldx_high D large cost ne
  obtain ⟨a,b,c,d,e⟩ := stpa_keys _ hit vector A pick
  have keep (q : ℕ) (m : q ∈ A) := sub (List.mem_toFinset.mpr m)
  exact ⟨vector, index, keep _ a, keep _ b, keep _ c, keep _ d, keep _ e⟩

#print axioms stpa_root
#print axioms stpa_test
#print axioms stpa_unique
#print axioms stpa_exclude
#print axioms stpa_remaining
#print axioms stpa_keys
#print axioms stpa_complete

end FiveSeedForest
