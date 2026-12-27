import AlyssumLoss
import AlyssumTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z : ℕ}

theorem aly_total (D Z : ℕ) (bp : 0<B) :
    ∑ b∈alyFree D Z,∑ p∈Ioc B D,alyLoss p b ≤
      ((4:ℚ)/B)*(∑ b∈alyFree D Z,(1:ℚ)/b) := by
  rw [sum_comm]
  have bulk : 0≤∑ b∈alyFree D Z,(1:ℚ)/b := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p∈Ioc B D,(4*((1:ℚ)/(p:ℚ)^2))*(∑ b∈alyFree D Z,(1:ℚ)/b) :=
      sum_le_sum fun _ hp => aly_column D Z (bp.trans (mem_Ioc.mp hp).1)
    _ = (4*(∑ p∈Ioc B D,(1:ℚ)/(p:ℚ)^2))*(∑ b∈alyFree D Z,(1:ℚ)/b) := by
      rw [←Finset.sum_mul,←Finset.mul_sum]
    _ ≤ (4*((1:ℚ)/B))*(∑ b∈alyFree D Z,(1:ℚ)/b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aly_tail bp) (by norm_num)) bulk
    _ = _ := by ring

theorem aly_retained (big : 4≤B) (cover : ∀ p : ℕ, p.Prime → p≤B → p∣Z) :
    (1-(4:ℚ)/B)*(∑ b∈alyFree D Z,(1:ℚ)/b) ≤ ∑ A∈alyFamily D Z,alnMass A := by
  have bound := sum_le_sum (s:=alyFree D Z) (fun _ hb => aly_pointwise big cover hb)
  rw [sum_add_distrib,←sum_filter] at bound
  rw [aly_equal]
  unfold alyGood
  have tail := aly_total D Z (by omega : 0<B)
  linarith only [bound,tail]

theorem aly_mass (big : 4≤B) (zp : 0<Z) (cover : ∀ p : ℕ, p.Prime → p≤B → p∣Z) :
    (1-(4:ℚ)/B)*alyH D*alyEuler Z ≤ ∑ A∈alyFamily D Z,alnMass A := by
  have low : (4:ℚ)≤B := by exact_mod_cast big
  have pos : (0:ℚ)<B := by linarith
  have nn : 0≤1-(4:ℚ)/B := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using low))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (aly_free_mass D zp) nn).trans (aly_retained big cover)

#print axioms aly_total
#print axioms aly_retained
#print axioms aly_mass

end FiveSeedForest
