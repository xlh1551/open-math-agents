import Pandanus53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

/-- Prefix paths in reverse order. Each entry chooses whether to include a prime. -/
theorem ppv09_part000 :
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,true,false,true,false,false,true,true] = true := by
  decide +kernel

theorem ppv09_part001 :
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true := by
  decide +kernel

theorem ppv09_part002 :
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [false,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,true,true,true,true,false,true,false,false,true,true] = true ∧
    pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [true,true,false,false,true,true] = true := by
  decide +kernel

theorem ppv_g09 : pnxPiece true (1,3,3,2,3) (mmxLowGroups[8]!).2 [] =
    true :=
  (pnx_join ppv09_part001.2.2.2.2.2.2.2.2.2.1 (pnx_join ppv09_part001.2.2.2.1 (pnx_join (pnx_join (pnx_join ppv09_part001.2.2.2.2.2.2.2.2.1 (pnx_join (pnx_join ppv09_part001.2.2.2.2.2.2.2.1 (pnx_join ppv09_part001.2.2.2.2.2.2.1 (pnx_join ppv09_part001.2.2.2.2.2.1 (pnx_join ppv09_part000.2.2.2.2.2.2.2.2.2.2 (pnx_join ppv09_part001.2.2.2.2.1 (pnx_join (pnx_join ppv09_part000.2.2.2.2.2.2.2.2.2.1 (pnx_join ppv09_part000.2.2.2.2.2.2.2.2.1 (pnx_join ppv09_part000.2.2.2.2.2.2.2.1 (pnx_join ppv09_part000.2.2.2.2.2.2.1 (pnx_join ppv09_part000.2.2.2.2.2.1 (pnx_join (pnx_join (pnx_join ppv09_part000.2.2.2.1 (pnx_join ppv09_part000.2.1 (pnx_join ppv09_part000.2.2.1 (pnx_join (pnx_join (pnx_join (pnx_join (pnx_join (pnx_join (pnx_join (pnx_join ppv09_part001.2.2.1 (pnx_join (pnx_join ppv09_part002.2.2.1 ppv09_part000.1) ppv09_part001.2.2.2.2.2.2.2.2.2.2.1)) ppv09_part001.2.2.2.2.2.2.2.2.2.2.2) ppv09_part001.2.1) ppv09_part002.2.2.2.1) ppv09_part002.2.2.2.2.1) ppv09_part002.2.1) ppv09_part002.2.2.2.2.2.1) ppv09_part002.2.2.2.2.2.2.1)))) ppv09_part001.1) ppv09_part002.2.2.2.2.2.2.2.1)))))) ppv09_part002.2.2.2.2.2.2.2.2.1)))))) ppv09_part002.2.2.2.2.2.2.2.2.2)) ppv09_part002.1) ppv09_part000.2.2.2.2.1)))

#print axioms ppv09_part000
#print axioms ppv09_part001
#print axioms ppv09_part002
#print axioms ppv_g09

end FiveSeedForest
