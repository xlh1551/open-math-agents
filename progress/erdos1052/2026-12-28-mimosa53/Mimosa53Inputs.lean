import Mimosa53Flags

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem mmx_outer (b : Bool) (h : ChvVector) (G : Finset ℕ) :
    mlwOutside b h G = mmxOuter b G * fmtRatio h / lrwRate^fmtBits h := by
  unfold mlwOutside mmxOuter
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem mmx_binary (h : ChvVector) (G : Finset ℕ) :
    mlwBinary h G = mmxBinary G / (fmtRatio h * fmtMu .primary h) := by
  unfold mlwBinary mmxBinary
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem mmx_rate : gerRep 14001 14000 lrwRate := by norm_num [gerRep, lrwRate]

/-- Starting fractions for a free list and a vector. The two denominators
remain positive without reducing either fraction. -/
theorem mmx_inputs {b : Bool} {g : MmxFree} (p q r s t : ℕ) (flag : mmxFlagOk b g) :
    let v : ChvVector := (p,q,r,s,t)
    let m := fmtBits v
    let h := 2*2^m
    let k := 3*chvProduct 53 v
    MttInputs (g.o*h*14000^m) (g.od*k*14001^m)
      (g.a*k*gypDen p q r s t) (g.ad*h*gypNum .primary p q r s t)
      (mlwOutside b v g.keys.toFinset) (mlwBinary v g.keys.toFinset) := by
  let v : ChvVector := (p,q,r,s,t)
  constructor
  · rw [mmx_outer]
    exact gyp_div (ger_mul flag.1 (gyp_ratio v)) (ger_pow mmx_rate (fmtBits v))
      (pow_pos (zero_lt_one.trans_le lrw_rate) _)
  rw [mmx_binary, div_mul_eq_div_div]
  exact gyp_div (gyp_div flag.2 (gyp_ratio v) (fmt_ratio_pos v))
    (gyp_mu .primary p q r s t) (fmt_mu_pos .primary v)

#print axioms mmx_outer
#print axioms mmx_binary
#print axioms mmx_rate
#print axioms mmx_inputs

end FiveSeedForest
