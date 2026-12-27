import Jonquil41Cuts

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (h : ChvVector) (G : Finset ℕ)

theorem jct_outer :
    ibsOutside h G = jctOuter G * ibsRatio h / hbwRate^ibsBits h := by
  unfold ibsOutside jctOuter
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem jct_binary :
    ibsBinary h G = jctBinary G / (ibsRatio h * ibsMu h) := by
  unfold ibsBinary jctBinary
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def jctScale (v : ChvVector) : ℚ := ibsMu v * hbwRate^ibsBits v

theorem jct_joint :
    ibsOutside h G * ibsBinary h G * jctScale h =
      jctOuter G * jctBinary G := by
  have fp := zero_lt_one.trans_le hbw_rate
  have rp := ibs_ratio_pos h
  have mp := ibs_mu_pos h
  rw [jct_outer, jct_binary, div_mul_div_comm, div_mul_eq_mul_div]
  apply (div_eq_iff (by positivity)).mpr
  unfold jctScale
  ring

/-- A single comparison before normalization covers all free choices. -/
theorem jct_scale {a f b : ℚ} (lo : a ≤ jctOuter G * jctBinary G * f)
    (hi : ibsOutside h G * ibsBinary h G * f ≤ b) : a ≤ jctScale h * b := by
  have pos : 0 < jctScale h :=
    mul_pos (ibs_mu_pos h) (pow_pos (zero_lt_one.trans_le hbw_rate) _)
  apply lo.trans
  rw [←jct_joint h G, mul_comm _ (jctScale h), mul_assoc]
  exact mul_le_mul_of_nonneg_left hi pos.le

theorem jct_root (root : ixbRoot h G) :
    (jctU:ℚ)/jctUd ≤ jctScale h ∧
    (jctC:ℚ)/jctCd ≤ jctScale h * ixb41^h.2.2.2.1 ∧
    (jctZ:ℚ)/jctZd ≤ jctScale h * ixb79^h.2.2.2.2 := by
  obtain ⟨u, c, z⟩ := jct_cuts root.2.2.1
  have first := jct_scale h G u (ixb_joint root.2.2.2)
  rw [mul_one] at first
  exact ⟨first, jct_scale h G c (ixb_cost41 root.2.2.2),
    jct_scale h G z (ixb_cost79 root.2.2.2)⟩

#print axioms jct_outer
#print axioms jct_binary
#print axioms jct_joint
#print axioms jct_scale
#print axioms jct_root

end FiveSeedForest
