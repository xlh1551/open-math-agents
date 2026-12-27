import Juniper41Rates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (p q r s t : ℕ) {g : JctFree} {G : Finset ℕ}

theorem jnp_binary {a b : ℕ} (rep : jbrRep a b (jctBinary G)) :
    let v : ChvVector := (p,q,r,s,t)
    jbrRep (a*(3*chvProduct 41 v)*jnpDen p q r s t)
      (b*(2*2^ibsBits v)*jnpNum p q r s t) (ibsBinary v G) := by
  let v : ChvVector := (p,q,r,s,t)
  have ratio := jnp_div rep (jnp_ratio v) (ibs_ratio_pos v)
  dsimp only
  rw [jct_binary, div_mul_eq_div_div]
  exact jnp_div ratio (jnp_mu p q r s t) (ibs_mu_pos v)

/-- The exact four natural arguments for the search on a fixed free subset. -/
theorem jnp_inputs (flag : jctFlagOk g G) :
    let v : ChvVector := (p,q,r,s,t)
    let m := ibsBits v
    let h := 2*2^m
    let k := 3*chvProduct 41 v
    let den := jnpDen p q r s t
    JbrInputs (g.o*h*36000^m) (g.od*k*36001^m)
      (g.b0*k*den) (g.d0*h*jnpNum p q r s t)
      (ibsOutside v G) (ibsBinary v G) := by
  let v : ChvVector := (p,q,r,s,t)
  refine ⟨?_, jnp_binary p q r s t flag.2⟩
  rw [jct_outer]
  exact jnp_div (jbr_mul flag.1 (jnp_ratio v)) (jbr_pow jnp_rate (ibsBits v))
    (pow_pos (zero_lt_one.trans_le hbw_rate) _)

def jnpCuts (m mu den s t : ℕ) : Bool :=
  let a := 36000^m
  let b := 36001^m
  (jctUd*(mu*b)).blt (jctU*(den*a)) ||
  (jctCd*(mu*b*1000045^s)).blt (jctC*(den*a*1000000^s)) ||
  (jctZd*(mu*b*1000040^t)).blt (jctZ*(den*a*1000000^t))

theorem jnp_checks (ok : ixbRoot (p,q,r,s,t) G) :
    jnpCuts (ibsBits (p,q,r,s,t)) (jnpNum p q r s t) (jnpDen p q r s t) s t = false := by
  have scale := jbr_mul (jnp_mu p q r s t) (jbr_pow jnp_rate (ibsBits (p,q,r,s,t)))
  obtain ⟨u, c, z⟩ := jct_root _ _ ok
  have u0 := jbr_cmp ⟨jct_pos.1, rfl⟩ scale u
  have c0 := jbr_cmp ⟨jct_pos.2.1, rfl⟩ (jbr_mul scale (jbr_pow jbr_rate41 s)) c
  have z0 := jbr_cmp ⟨jct_pos.2.2, rfl⟩ (jbr_mul scale (jbr_pow jbr_rate79 t)) z
  simp only [jnpCuts, u0, c0, z0, Bool.false_or]

#print axioms jnp_binary
#print axioms jnp_inputs
#print axioms jnp_checks

end FiveSeedForest
