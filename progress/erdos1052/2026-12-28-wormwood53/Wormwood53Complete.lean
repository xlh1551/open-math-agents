import Wormwood53Special

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

def wmwA : ℕ := 172471459978933384214259527924884184877
def wmwB : ℕ := 170141183460469231731687303715884105728

theorem wmw_price :
    0 < wmwB ∧ ((wmwA:ℚ)/wmwB) * fmtRatio tmxH50.1 = arnRatio wmwKeys := by
  decide +kernel

/-- Removing the eighteen mandatory ordinary vertices gives one
initial interval, irrespective of the presence of the optional key. -/
theorem wmw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let W := anchorForest n S \ wmwKeys
    vltReady n S W wmwPool.toFinset ∧ wmwSpecial W ∧
    (∀ q ∈ W, q ∉ wmwKeys) ∧
    1/vsaDelta ≤ (wmwA:ℚ)/wmwB * arnRatio W ∧
    (wmwA:ℚ)/wmwB * arnRatio W ≤ vsaDelta ∧
    W.card + 20 ≤ (insert 2 (sourceForest n S 2)).card := by
  intro W
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have low : fmtRatio tmxH50.1 ≤ arnRatio (anchorForest n S) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).1
  have upper := vsa_binary D shape vector ((by decide : 55 ≤ 163).trans
    (wst_complete D large cost at60).2.1)
  have pos := (by norm_num : (0:ℚ) < 2/3).trans urt_global.1
  have eq : fmtRatio tmxH50.1 * ((wmwA:ℚ)/wmwB * arnRatio W) =
      arnRatio (anchorForest n S) := by
    rw [←mul_assoc, mul_comm (fmtRatio _), wmw_price.2, mul_comm]
    exact tus_ratio (wmw_inside D large cost at60)
  refine ⟨wmw_room D large cost at60, wmw_special D large cost at60,
    fun _ qm => (mem_sdiff.mp qm).2, le_of_mul_le_mul_left ?_ pos,
    le_of_mul_le_mul_left ?_ pos, wmw_count D large cost at60⟩
  · rw [eq, ←mul_div_assoc, mul_one]
    exact (div_le_self pos.le vsa_positive.2).trans low
  rw [eq]
  exact upper

#print axioms wmw_price
#print axioms wmw_complete

end FiveSeedForest
