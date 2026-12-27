import GoldenrodCuts

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (h : ChvVector) (G : Finset ℕ)

theorem gld_outer :
    fmtOutside h G = gldOuter G * fmtRatio h / flbRate^fmtBits h := by
  unfold fmtOutside gldOuter
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem gld_binary (j : EybMode) :
    fmtBinary j h G = gldBinary j G / (fmtRatio h * fmtMu j h) := by
  unfold fmtBinary gldBinary
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def gldScale (v : ChvVector) : ℚ := fmtMu .primary v * flbRate^fmtBits v

theorem gld_joint :
    fmtOutside h G * fmtBinary .primary h G * gldScale h =
      gldOuter G * gldBinary .primary G := by
  have fp := zero_lt_one.trans_le flb_rate
  have rp := fmt_ratio_pos h
  have mp := fmt_mu_pos .primary h
  rw [gld_outer, gld_binary, div_mul_div_comm, div_mul_eq_mul_div]
  apply (div_eq_iff (by positivity)).mpr
  unfold gldScale
  ring

/-- A single comparison before normalization covers all free choices. -/
theorem gld_scale {a f b : ℚ} (lo : a ≤ gldOuter G * gldBinary .primary G * f)
    (hi : fmtOutside h G * fmtBinary .primary h G * f ≤ b) : a ≤ gldScale h * b := by
  have pos : 0 < gldScale h :=
    mul_pos (fmt_mu_pos .primary h) (pow_pos (zero_lt_one.trans_le flb_rate) _)
  apply lo.trans
  rw [←gld_joint h G, mul_comm _ (gldScale h), mul_assoc]
  exact mul_le_mul_of_nonneg_left hi pos.le

theorem gld_root (root : gznRoot h G) :
    (gldU:ℚ)/gldUd ≤ gldScale h ∧
    (gldC:ℚ)/gldCd ≤ gldScale h * gzn53^h.2.2.2.1 ∧
    (gldZ:ℚ)/gldZd ≤ gldScale h * gzn79^h.2.2.2.2 := by
  obtain ⟨u, c, z⟩ := gld_cuts root.2.2.1
  have first := gld_scale h G u (gzn_joint root.2.2.2 .primary)
  rw [mul_one] at first
  exact ⟨first, gld_scale h G c (gzn_cost53 root.2.2.2),
    gld_scale h G z (gzn_cost79 root.2.2.2)⟩

#print axioms gld_outer
#print axioms gld_binary
#print axioms gld_joint
#print axioms gld_scale
#print axioms gld_root

end FiveSeedForest
