import FiveHigh41ForcesFiveOfSixCover
import FiveHigh41ForcesFiveOfSixTail

namespace FiveHigh41ForcesFiveOfSix
open FiveNoFive Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option profiler true

theorem forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 5≤(quotaPrimes.filter (fun p => p∣n)).card := by
  by_contra absent
  have setEq : S=high41Set.toFinset := shape.trans (by decide)
  have cover := certifiedCover D shape big h13
  have smallCount : (quotaPrimes.filter (fun p => p∣n)).card≤4 := by omega
  have quotaCount : ((small (ordinary n S) 524287)∩quotaPrimes).card≤4 := by
    rw [quota_divisibility_filter D (C:=quotaPrimes) (t:=524287)]
    · exact smallCount
    · rw [shape]; decide +kernel
  apply weighted_mass D big (s:=high41Set) setEq (by decide : 2≤524287)
    (fun _ => 8) (support41_exponents_at_least_eight D shape big h13)
    cells cellsOk (by simpa only [cellsEntries] using cover) oddSmooth
    (fun k km => (known_odd_smooth_41 D shape k km).imp_right
      (fun h => ⟨h.1.imp_left (fun ht => by omega),h.2⟩))
    (delta:=(4592153/10000000000:ℚ)) (bound:=(19990756261333561666102929563412962807721792661/10000000000000000000000000000000000000000000000:ℚ))
  · apply (weighted_table_bound_quota D high41Set allowed setEq wKids wUpper wTransfer
      quotaFactor (by decide +kernel) cover baseWeightsOk weightsOk quotaCount).trans
    refine (mul_le_mul_of_nonneg_right headOk (show 0≤quotaFactor^(4:ℕ) by decide +kernel)).trans ?_
    decide +kernel
  · rw [shape]; exact certifiedTail
  · rw [shape]; exact certifiedNumeric
#print axioms forced
end FiveHigh41ForcesFiveOfSix
