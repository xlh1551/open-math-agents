import Jonquil41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Exact premiums with one common denominator. -/
def jnpNum (p q r s t : ℕ) : ℕ :=
  1000028^p * 1000025^q * 1000025^r * 1000003^s * 1000003^t

def jnpDen (p q r s t : ℕ) : ℕ := 1000000^(p+q+r+s+t)

theorem jnp_div {a b c d : ℕ} {x y : ℚ} (hx : jbrRep a b x) (hy : jbrRep c d y)
    (pos : 0 < y) : jbrRep (a*d) (b*c) (x/y) := by
  have cp : 0 < c := by
    by_contra! zero
    have eq := hy.2
    rw [Nat.eq_zero_of_le_zero zero, Nat.cast_zero, zero_div] at eq
    exact pos.ne eq
  have inv : jbrRep d c y⁻¹ := ⟨cp, by rw [←hy.2, inv_div]⟩
  rw [div_eq_mul_inv]
  exact jbr_mul hx inv

theorem jnp_rate : jbrRep 36001 36000 hbwRate := by norm_num [jbrRep, hbwRate]

theorem jnp_ratio (v : ChvVector) :
    jbrRep (2*2^ibsBits v) (3*chvProduct 41 v) (ibsRatio v) := by
  constructor
  · unfold chvProduct
    positivity
  · simp [ibsRatio, csmRatio]

theorem jnp_premium (w : ℕ) :
    jbrRep (1000000 + hlpP w) 1000000 (hlpRate w) := by
  norm_num [jbrRep, hlpRate]

theorem jnp_mu (p q r s t : ℕ) :
    jbrRep (jnpNum p q r s t) (jnpDen p q r s t) (ibsMu (p,q,r,s,t)) := by
  have h := jbr_mul (jbr_pow (jnp_premium 11) p) (jbr_pow (jnp_premium 17) q)
  have h1 := jbr_mul h (jbr_pow (jnp_premium 19) r)
  have h2 := jbr_mul h1 (jbr_pow (jnp_premium 41) s)
  have h3 := jbr_mul h2 (jbr_pow (jnp_premium 79) t)
  have eq : ibsMu (p,q,r,s,t) = hlpRate 11^p * hlpRate 17^q *
      hlpRate 19^r * hlpRate 41^s * hlpRate 79^t := by
    simp [ibsMu, crlLabels, ibsGet, mul_assoc]
  rw [eq]
  simp only [jnpDen, pow_add]
  exact h3

#print axioms jnp_div
#print axioms jnp_rate
#print axioms jnp_ratio
#print axioms jnp_premium
#print axioms jnp_mu

end FiveSeedForest
