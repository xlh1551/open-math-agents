import GypsophilaRates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (p q r s t : ℕ) {g : GldFree} {G : Finset ℕ}

theorem gyp_binary (j : EybMode) {a b : ℕ} (rep : gerRep a b (gldBinary j G)) :
    let v : ChvVector := (p,q,r,s,t)
    gerRep (a*(3*chvProduct 53 v)*gypDen p q r s t)
      (b*(2*2^fmtBits v)*gypNum j p q r s t) (fmtBinary j v G) := by
  let v : ChvVector := (p,q,r,s,t)
  have ratio := gyp_div rep (gyp_ratio v) (fmt_ratio_pos v)
  dsimp only
  rw [gld_binary, div_mul_eq_div_div]
  exact gyp_div ratio (gyp_mu j p q r s t) (fmt_mu_pos j v)

/-- The exact eight natural arguments for the search on a fixed free subset. -/
theorem gyp_inputs (flag : gldFlagOk g G) :
    let v : ChvVector := (p,q,r,s,t)
    let m := fmtBits v
    let h := 2*2^m
    let k := 3*chvProduct 53 v
    let den := gypDen p q r s t
    GerInputs (g.o*h*160000^m) (g.od*k*160001^m)
      (g.b0*k*den) (g.d0*h*gypNum .primary p q r s t)
      (g.b1*k*den) (g.d1*h*gypNum .secondary p q r s t)
      (g.b2*k*den) (g.d2*h*gypNum .tertiary p q r s t)
      (fmtOutside v G) (fun j => fmtBinary j v G) := by
  let v : ChvVector := (p,q,r,s,t)
  refine ⟨?_, gyp_binary p q r s t .primary flag.2.1,
    gyp_binary p q r s t .secondary flag.2.2.1,
    gyp_binary p q r s t .tertiary flag.2.2.2⟩
  rw [gld_outer]
  exact gyp_div (ger_mul flag.1 (gyp_ratio v)) (ger_pow gyp_rate (fmtBits v))
    (pow_pos (zero_lt_one.trans_le flb_rate) _)

def gypCuts (m mu den s t : ℕ) : Bool :=
  let a := 160000^m
  let b := 160001^m
  (gldUd*(mu*b)).blt (gldU*(den*a)) ||
  (gldCd*(mu*b*1000045^s)).blt (gldC*(den*a*1000000^s)) ||
  (gldZd*(mu*b*1000040^t)).blt (gldZ*(den*a*1000000^t))

theorem gyp_checks (ok : gznRoot (p,q,r,s,t) G) :
    gypCuts (fmtBits (p,q,r,s,t)) (gypNum .primary p q r s t) (gypDen p q r s t) s t = false := by
  have scale := ger_mul (gyp_mu .primary p q r s t) (ger_pow gyp_rate (fmtBits (p,q,r,s,t)))
  obtain ⟨u, c, z⟩ := gld_root _ _ ok
  have u0 := ger_cmp ⟨gld_pos.1, rfl⟩ scale u
  have c0 := ger_cmp ⟨gld_pos.2.1, rfl⟩ (ger_mul scale (ger_pow ger_rate53 s)) c
  have z0 := ger_cmp ⟨gld_pos.2.2, rfl⟩ (ger_mul scale (ger_pow ger_rate79 t)) z
  simp only [gypCuts, u0, c0, z0, Bool.false_or]

#print axioms gyp_binary
#print axioms gyp_inputs
#print axioms gyp_checks

end FiveSeedForest
