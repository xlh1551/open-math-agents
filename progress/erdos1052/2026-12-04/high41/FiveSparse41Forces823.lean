import FiveSparse41Cover823
import FiveSparse41SmoothData
import FiveSparse41WeightData
import FiveSparse41Head

namespace FiveSparse41
open Finset FiveNoFive BoundedFactorProducts
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

theorem forced823 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 823∣n := by
  by_contra missing
  have setEq : S=sparseSet.toFinset := shape.trans (by decide)
  have cover := sparseCover823 D shape big h13 missing
  have coverCells : small (ordinary n S) 16777215⊆(sparseCells.flatMap Cell.entries).toFinset := by
    rwa [sparseCells_allowed]
  apply weighted_mass D big (s:=sparseSet) setEq (by decide : 2≤16777215)
    (fun _ => 8) (support41_exponents_at_least_eight D shape big h13)
    sparseCells sparseCells_ok coverCells sparseSmooth (known_41 D shape)
    (delta:=(1589/78125000:ℚ)) (bound:=(9999597259/5000000000:ℚ))
  · apply (weighted_table_bound D sparseSet sparseAllowed setEq sparseWeightKidsFast sparseUpper sparseTransferFast
      sparseWeights_ok cover).trans
    exact sparseHeadBound
  · rw [shape,sparseSmooth_sum]; decide +kernel
  · rw [shape]; decide +kernel
#print axioms forced823
end FiveSparse41
