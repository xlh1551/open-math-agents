import Pandanus53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

/-- Prefix paths in reverse order. Each entry chooses whether to include a prime. -/
theorem ppv17_part000 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv17_part001 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv17_part002 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true] = true := by
  decide +kernel

theorem ppv17_part003 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv17_part004 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [true,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv17_part005 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv17_part006 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true ∧
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false] = true := by
  decide +kernel

theorem ppv17_part007 :
    pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,true] = true := by
  decide +kernel

theorem ppv_g17 : pnxPiece false (1,2,2,4,3) (mmxHighGroups[5]!).2 [] =
    true :=
  (pnx_join ppv17_part006.2.2 (pnx_join (pnx_join (pnx_join ppv17_part001.2.2.2.2.2.1 (pnx_join (pnx_join ppv17_part001.2.2.2.2.2.2.2.2.2.2.1 (pnx_join ppv17_part001.2.2.2.2.2.2.2.2.2.1 (pnx_join ppv17_part001.2.2.2.2.2.2.2.2.1 (pnx_join ppv17_part001.2.2.2.2.1 (pnx_join (pnx_join ppv17_part001.2.2.2.2.2.2.2.1 (pnx_join ppv17_part001.2.2.2.2.2.2.1 (pnx_join ppv17_part000.2.2.2.2 (pnx_join ppv17_part001.2.2.1 (pnx_join ppv17_part001.2.1 (pnx_join (pnx_join ppv17_part001.2.2.2.1 (pnx_join (pnx_join ppv17_part000.2.1 (pnx_join ppv17_part000.2.2.2.1 (pnx_join ppv17_part006.1 ppv17_part001.1))) ppv17_part002.2.2.2.2.2.2.1)) (pnx_join ppv17_part000.2.2.1 (pnx_join (pnx_join ppv17_part002.1 (pnx_join ppv17_part004.2.2 (pnx_join (pnx_join ppv17_part007 (pnx_join ppv17_part005.2 (pnx_join ppv17_part002.2.1 (pnx_join (pnx_join (pnx_join (pnx_join (pnx_join ppv17_part005.1 (pnx_join (pnx_join (pnx_join (pnx_join ppv17_part006.2.1 ppv17_part003.1) ppv17_part003.2) ppv17_part001.2.2.2.2.2.2.2.2.2.2.2) ppv17_part002.2.2.1)) ppv17_part004.2.1) ppv17_part002.2.2.2.1) ppv17_part002.2.2.2.2.1) ppv17_part004.1)))) ppv17_part000.1))) ppv17_part002.2.2.2.2.2.1)))))))) ppv17_part002.2.2.2.2.2.2.2.1))))) ppv17_part002.2.2.2.2.2.2.2.2.1)) ppv17_part002.2.2.2.2.2.2.2.2.2.1) ppv17_part002.2.2.2.2.2.2.2.2.2.2))

#print axioms ppv17_part000
#print axioms ppv17_part001
#print axioms ppv17_part002
#print axioms ppv17_part003
#print axioms ppv17_part004
#print axioms ppv17_part005
#print axioms ppv17_part006
#print axioms ppv17_part007
#print axioms ppv_g17

end FiveSeedForest
