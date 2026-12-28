import Stellaria53Part10

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stlr_root : stlrPart [] = true :=
  (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.1 (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.2.1 (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.1 (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.1 (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stlr_join stlr_bin_00.2.2.2.2.1 (stlr_join stlr_bin_01.2.2.1 (stlr_join stlr_bin_00.2.2.2.1 (stlr_join stlr_bin_00.2.1 (stlr_join stlr_bin_01.1 (stlr_join (stlr_join stlr_bin_00.2.2.1 (stlr_join stlr_bin_00.1 stlr_bin_04.1)) (stlr_join stlr_bin_03.2 (stlr_join (stlr_join (stlr_join stlr_bin_09.2 (stlr_join (stlr_join stlr_bin_05 (stlr_join stlr_bin_02.2 (stlr_join (stlr_join (stlr_join (stlr_join (stlr_join (stlr_join (stlr_join (stlr_join (stlr_join stlr_bin_09.1 (stlr_join (stlr_join (stlr_join (stlr_join stlr_bin_10.1 (stlr_join (stlr_join stlr_bin_08.2 stlr_bin_02.1) stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stlr_bin_04.2) stlr_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) stlr_bin_01.2.2.2.1) stlr_bin_01.2.2.2.2.1) stlr_bin_00.2.2.2.2.2.1) (stlr_join (stlr_join (stlr_join (stlr_join stlr_bin_03.1 stlr_bin_07) stlr_bin_01.2.2.2.2.2.1) stlr_bin_01.2.2.2.2.2.2.1) stlr_bin_00.2.2.2.2.2.2.2.2.2.2.1)) stlr_bin_01.2.1) stlr_bin_01.2.2.2.2.2.2.2.1) stlr_bin_01.2.2.2.2.2.2.2.2.1) stlr_bin_10.2))) stlr_bin_01.2.2.2.2.2.2.2.2.2.1)) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.1) stlr_bin_06)))))))))) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.1)) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.1))) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.1) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) stlr_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) stlr_bin_08.1))

theorem stlr_test : paeCheck pnxFermat 3 false stlrVector sgoHigh77 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false pnxFermat 3 22000))
      (test : P [] = true) : paeCheck pnxFermat 3 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := stlrVector) (M := sgoHigh77) stlrPart stlrFinish rfl rfl stlr_root

theorem stlr_unique : ∀ z ∈ sgoHighGroups, z.1 = stlrVector → z.2 = sgoHigh77 := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

/-- Use a checked family for its own vector. Keep the search parameters
abstract until the membership and disjointness proofs are in place. -/
theorem stlr_apply {v : ChvVector} {M : List (List ℕ)} {more : ℕ → Bool} {f : ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2)
    (unique : ∀ z ∈ sgoHighGroups, z.1 = v → z.2 = M)
    (ready : sliReady (v,M)) (pass : paePass more)
    (test : paeCheck more f false v M = true) :
    chvVector (sourceForest n S 2) 53 ≠ v := by
  intro same
  obtain ⟨A, listed, dis⟩ := stx_pick (v := v) (M := M) D large cost ne same unique
  have ok : sliReady (chvVector (sourceForest n S 2) 53,M) := by
    rw [same]
    exact ready
  have checked : paeCheck more f false (chvVector (sourceForest n S 2) 53) M = true := by
    rw [same]
    exact test
  exact sli_reject (n := n) (S := S) (A := A) (M := M) (more := more) (f := f)
    D large cost ne listed dis ok pass checked

theorem stlr_ne (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) : n.factorization 11 ≠ 2 := by
  have branch := (sldx_three D large cost three).1
  exact fun e => (by decide : ¬4 ∣ 2) (e ▸ branch)

theorem stlr_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    chvVector (sourceForest n S 2) 53 ≠ stlrVector :=
  stlr_apply (v := stlrVector) (M := sgoHigh77) (more := pnxFermat) (f := 3)
    D large cost ne stlr_unique stlr_ready pnx_pass stlr_test

def stlrLast : List (ChvVector × ℕ) := [((3,3,3,3,1),59), ((3,3,4,1,2),58)]

theorem stlr_remaining : ∀ t ∈ stxLast, t.1 ≠ stlrVector →
    3 ≤ t.1.2.2.1 ∧ (t.2 = 58 ∨ t.2 = 59) ∧ t ∈ stlrLast := by
  decide +kernel

/-- At charge three there are only two possible charge vectors. -/
theorem stlr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    let T := sourceForest n S 2
    3 ≤ charge T 19 ∧ (kdnM n S = 58 ∨ kdnM n S = 59) ∧
      (chvVector T 53,kdnM n S) ∈ stlrLast := by
  have ne := stlr_ne D large cost three
  exact stlr_remaining _ (stx_last D large cost three).2.2 (stlr_exclude D large cost ne)

#print axioms stlr_root
#print axioms stlr_test
#print axioms stlr_unique
#print axioms stlr_apply
#print axioms stlr_ne
#print axioms stlr_exclude
#print axioms stlr_remaining
#print axioms stlr_complete

end FiveSeedForest
