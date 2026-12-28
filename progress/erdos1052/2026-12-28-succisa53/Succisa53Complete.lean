import Succisa53Part29

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sccx_root : sccxPart [] = true :=
  (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_05.2.1 (sccx_join sccx_bin_17.2.2 (sccx_join (sccx_join (sccx_join sccx_bin_27.2.2.2.2 (sccx_join sccx_bin_02.2.2.2.1 (sccx_join (sccx_join sccx_bin_00.2.2.2.1 (sccx_join (sccx_join (sccx_join sccx_bin_02.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_02.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_00.2.2.1 (sccx_join sccx_bin_02.2.1 (sccx_join sccx_bin_01.2.1 (sccx_join sccx_bin_15.2.2 (sccx_join (sccx_join sccx_bin_28.2.1 (sccx_join sccx_bin_23.2.2.2 (sccx_join (sccx_join sccx_bin_20.1 sccx_bin_22.2.1) (sccx_join (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_28.2.2.2.2.2.2.2 (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sccx_join sccx_bin_16.1 sccx_bin_19.1))) sccx_bin_01.2.2.2.1)) sccx_bin_11.2.1)))) sccx_bin_01.2.2.2.2))))) sccx_bin_02.2.2.2.2.2.2.2)) (sccx_join sccx_bin_00.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_12.2.1 (sccx_join (sccx_join sccx_bin_00.2.1 (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_09.2.1 (sccx_join sccx_bin_20.2.2 (sccx_join (sccx_join (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_19.2.2 (sccx_join sccx_bin_05.2.2.1 sccx_bin_03.1)) sccx_bin_03.2.2.2.1)) sccx_bin_28.2.2.2.2.2.1) sccx_bin_03.2.2.2.2.1))) sccx_bin_03.2.2.2.2.2.1))) sccx_bin_03.2.2.2.2.2.2)) sccx_bin_05.2.2.2.2.1)))) (sccx_join (sccx_join (sccx_join sccx_bin_03.2.2.1 (sccx_join (sccx_join sccx_bin_05.2.2.2.1 (sccx_join sccx_bin_14.2.2 (sccx_join (sccx_join sccx_bin_11.2.2 (sccx_join (sccx_join (sccx_join sccx_bin_10.2.2.1 (sccx_join sccx_bin_26.1 sccx_bin_11.1)) (sccx_join sccx_bin_29.2.2.1 (sccx_join (sccx_join (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_29.2.2.2.2.1 (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_17.2.1 (sccx_join sccx_bin_29.2.2.2.1 (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_07.1 sccx_bin_26.2.1) sccx_bin_05.2.2.2.2.2.1) sccx_bin_05.2.2.2.2.2.2.1) sccx_bin_05.2.2.2.2.2.2.2.1))) sccx_bin_05.2.2.2.2.2.2.2.2) sccx_bin_06.2.2.1) (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_28.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_28.2.2.1 (sccx_join (sccx_join sccx_bin_29.1 (sccx_join sccx_bin_29.2.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_25.2 sccx_bin_24.1) sccx_bin_13.2.2) sccx_bin_06.2.2.2.1) sccx_bin_21.2.2) sccx_bin_06.2.2.2.2.1) sccx_bin_03.2.1) sccx_bin_06.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.1) sccx_bin_00.2.2.2.2.2) sccx_bin_06.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.1))) sccx_bin_06.2.2.2.2.2.2.2.2.2.1)) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_15.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (sccx_join sccx_bin_25.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_18.2.1 sccx_bin_14.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_29.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_06.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))) sccx_bin_07.2.2.1)) (sccx_join sccx_bin_28.2.2.2.2.2.2.1 (sccx_join (sccx_join sccx_bin_13.2.1 (sccx_join sccx_bin_29.2.2.2.2.2.2.2.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_20.2.1 (sccx_join (sccx_join sccx_bin_27.1 (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_21.2.1 (sccx_join (sccx_join sccx_bin_26.2.2.2 sccx_bin_04.1) sccx_bin_07.2.2.2.1)) sccx_bin_07.2.2.2.2.1) sccx_bin_29.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.1)) sccx_bin_07.2.2.2.2.2.2.1)) sccx_bin_23.2.1) sccx_bin_07.2.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.1) sccx_bin_13.1))) sccx_bin_07.2.2.2.2.2.2.2.2.2.1))) (sccx_join (sccx_join sccx_bin_27.2.2.2.1 (sccx_join (sccx_join sccx_bin_21.1 (sccx_join sccx_bin_07.2.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_22.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_24.2 (sccx_join (sccx_join sccx_bin_16.2 (sccx_join sccx_bin_15.2.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_00.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_05.1 sccx_bin_28.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_22.2.2) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_18.2.2) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_29.2.2.2.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_28.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_09.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_07.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))) sccx_bin_08.2.2.2.1)) sccx_bin_08.2.2.2.2.1) sccx_bin_08.1) sccx_bin_08.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.1)) (sccx_join sccx_bin_12.1 sccx_bin_10.1)) sccx_bin_08.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.1) (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_27.2.1 (sccx_join (sccx_join sccx_bin_10.2.1 (sccx_join sccx_bin_23.2.2.1 (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_01.1 sccx_bin_04.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_01.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_14.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_08.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join (sccx_join sccx_bin_26.2.2.1 sccx_bin_09.1) sccx_bin_09.2.2.2.1) (sccx_join (sccx_join sccx_bin_02.1 sccx_bin_17.1) sccx_bin_09.2.2.2.2.1)) sccx_bin_09.2.2.2.2.2.1) sccx_bin_08.2.1) sccx_bin_09.2.2.2.2.2.2.1) sccx_bin_09.2.2.2.2.2.2.2.1) sccx_bin_09.2.2.2.2.2.2.2.2.1)) sccx_bin_19.2.1) sccx_bin_09.2.2.2.2.2.2.2.2.2.1) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.1)))) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_06.1)))) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (sccx_join sccx_bin_02.2.2.2.2.2.1 (sccx_join (sccx_join (sccx_join sccx_bin_02.2.2.1 (sccx_join (sccx_join sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (sccx_join (sccx_join sccx_bin_06.2.1 (sccx_join sccx_bin_04.2.2 (sccx_join sccx_bin_23.1 sccx_bin_18.1))) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_27.2.2.1) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) sccx_bin_09.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) sccx_bin_10.2.2.2.1))) sccx_bin_10.2.2.2.2.1) sccx_bin_10.2.2.2.2.2))) sccx_bin_29.2.2.2.2.2.2.2.2.2.2.1) sccx_bin_12.2.2) sccx_bin_29.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem sccx_test : paeCheck pnxFermat 5 false sccxVector sgoHigh79 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false pnxFermat 5 22000))
      (test : P [] = true) : paeCheck pnxFermat 5 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := sccxVector) (M := sgoHigh79) sccxPart sccxFinish rfl rfl sccx_root

theorem sccx_unique : ∀ z ∈ sgoHighGroups, z.1 = sccxVector → z.2 = sgoHigh79 := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

theorem sccx_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    chvVector (sourceForest n S 2) 53 ≠ sccxVector :=
  stlr_apply (v := sccxVector) (M := sgoHigh79) (more := pnxFermat) (f := 5)
    D large cost ne sccx_unique sccx_ready pnx_pass sccx_test

/-- The last vector at first charge three is impossible on the high
branch. The previous classification bounds the first charge on both branches. -/
theorem sccx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    charge (sourceForest n S 2) 11 ≤ 2 := by
  have upper := sli_complete D large cost
  by_contra! bad
  have three : charge (sourceForest n S 2) 11 = 3 := by omega
  have ne := stlr_ne D large cost three
  exact sccx_exclude D large cost ne (stpa_complete D large cost three).1

#print axioms sccx_root
#print axioms sccx_test
#print axioms sccx_unique
#print axioms sccx_exclude
#print axioms sccx_complete

end FiveSeedForest
