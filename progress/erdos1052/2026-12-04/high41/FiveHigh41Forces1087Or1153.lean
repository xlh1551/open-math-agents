import FiveHigh41Forces1087Or1153Cover
import FiveHigh41Forces1087Or1153Tail

namespace FiveHigh41Forces1087Or1153
open FiveNoFive Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option profiler true

theorem forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 1087∣n ∨ 1153∣n := by
  by_contra absent
  have setEq : S=high41Set.toFinset := shape.trans (by decide)
  have cover := certifiedCover D shape big h13 (not_or.mp absent)
  apply weighted_mass D big (s:=high41Set) setEq (by decide : 2≤524287)
    (fun _ => 8) (support41_exponents_at_least_eight D shape big h13)
    cells cellsOk (by simpa only [cellsEntries] using cover) oddSmooth
    (fun k km => (known_odd_smooth_41 D shape k km).imp_right
      (fun h => ⟨h.1.imp_left (fun ht => by omega),h.2⟩))
    (delta:=(2277003/5000000000:ℚ)) (bound:=(9992344817/5000000000:ℚ))
  · exact (weighted_table_bound D high41Set allowed setEq wKids wUpper wTransfer
      weightsOk cover).trans headOk
  · rw [shape]; exact certifiedTail
  · rw [shape]; exact certifiedNumeric
#print axioms forced
end FiveHigh41Forces1087Or1153
