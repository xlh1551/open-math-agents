import Oleander53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {a d u v p j k c R T : ℕ} {r U A : ℚ}

theorem orr_scale (rp : 0 < r) (rep : gerRep d a (A/r)) :
    (d:ℚ) * r = a * A := by
  have ap : 0 < (a:ℚ) := by exact_mod_cast rep.1
  rw [mul_comm (a:ℚ)]
  exact (div_eq_div_iff ap.ne' rp.ne').mp rep.2

theorem orr_price (rep : gerRep v u (U/r)) :
    gerRep (v*(2^500+1)) (u*2^500) (U*(1+1/2^500)/r) := by
  rw [←div_mul_eq_mul_div]
  exact ger_mul rep nmx_delta

/-- A strict integer comparison forces the least missing prime below R. -/
theorem orr_force (rp : 0 < r) (rep : gerRep d a (A/r)) (jr : j ≤ R)
    (cut : d * R < a * (R-j)) : A * R < r * ((R:ℚ)-j) := by
  have ap : 0 < (a:ℚ) := by exact_mod_cast rep.1
  have cmp : (d:ℚ) * R < a * ((R:ℚ)-j) := by
    rw [←Nat.cast_sub jr]
    exact_mod_cast cut
  apply (mul_lt_mul_iff_right₀ ap).mp
  calc
    _ = r * (d * (R:ℚ)) := by rw [←mul_assoc, ←orr_scale rp rep]; ring
    _ < r * (a * ((R:ℚ)-j)) := mul_lt_mul_of_pos_left cmp rp
    _ = _ := by ring

/-- Strictness at the lower endpoint requires a successor after division. -/
theorem orr_lower (rp : 0 < r) (rep : gerRep v u (U/r)) (vu : v < u)
    (strict : U < (r-U)*p) : v/(u-v)+1 ≤ p := by
  have up : 0 < (u:ℚ) := by exact_mod_cast rep.1
  have cmp : (v:ℚ) < p*((u:ℚ)-v) := by
    apply (mul_lt_mul_iff_left₀ rp).mp
    have scale := orr_scale rp rep
    calc
      _ = u * U := scale
      _ < u * ((r-U)*p) := mul_lt_mul_of_pos_left strict up
      _ = _ := by rw [mul_assoc (p:ℚ), sub_mul (u:ℚ), scale]; ring
  rw [←Nat.cast_sub vu.le] at cmp
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt vu)).mpr
  exact_mod_cast cmp

/-- The linearized upper endpoint bounds p+1, directly in the form
needed for generation of shifted products. -/
theorem orr_upper (rp : 0 < r) (rep : gerRep d a (A/r))
    (cut : d * R < a * T)
    (upper : ((p:ℚ)+1)*(r*T-A*R) ≤ c*r*T) :
    p+1 ≤ c*(a*T)/(a*T-d*R) := by
  have ap : 0 < (a:ℚ) := by exact_mod_cast rep.1
  have cmp : ((p:ℚ)+1)*(a*(T:ℚ)-d*(R:ℚ)) ≤ c*(a*(T:ℚ)) := by
    apply (mul_le_mul_iff_left₀ rp).mp
    calc
      _ = a * (((p:ℚ)+1)*(r*T-A*R)) := by
        rw [mul_assoc, sub_mul, mul_right_comm (d:ℚ), orr_scale rp rep]
        ring
      _ ≤ a * (c*r*T) := mul_le_mul_of_nonneg_left upper ap.le
      _ = _ := by ring
  rw [←Nat.cast_mul, ←Nat.cast_mul, ←Nat.cast_sub cut.le] at cmp
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt cut)).mpr
  exact_mod_cast cmp

#print axioms orr_scale
#print axioms orr_price
#print axioms orr_force
#print axioms orr_lower
#print axioms orr_upper

end FiveSeedForest
