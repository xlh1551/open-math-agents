import BouvardiaNumber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem bov_exclude {z F e j : ℕ} {R : ℚ}
    (zm : z∈({11,17,19,41,53,79} : Finset ℕ))
    (low : 8191*2^e≤8192*F) (high : 8192*F≤8193*2^e)
    (eq : R=(F:ℚ)/(2^j*z)) (top : R≤1) (lo : 7/8≤R)
    (more : z=17 → 189/200≤R) : False := by
  simp only [mem_insert,mem_singleton] at zm
  have zp : 0<z := by omega
  have jp : 0<(2:ℕ)^j := by positivity
  rw [eq,div_le_one (by positivity)] at top
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)] at lo
  have upper : F≤2^j*z := by exact_mod_cast top
  have lower : 7*(2^j*z)≤F*8 := by exact_mod_cast lo
  have je : j≤e := by
    by_contra! bad
    have bound := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    have small := Nat.mul_le_mul_left (2^j) (show 11≤z by omega)
    omega
  let d := e-j
  have power : 2^e=(2:ℕ)^j*2^d := by rw [←pow_add,Nat.add_sub_of_le je]
  rw [power] at low high
  have a : 8191*2^d≤8192*z := by
    apply Nat.le_of_mul_le_mul_left _ jp
    rw [mul_left_comm _ 8191,mul_left_comm (2^j) 8192]
    omega
  have b : 7*8192*z≤8*8193*2^d := by
    apply Nat.le_of_mul_le_mul_left _ jp
    rw [mul_left_comm (2^j) (7*8192),mul_left_comm (2^j) (8*8193)]
    omega
  have c : 2^d<2^7 := by omega
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp c
  have pair : z=17 ∧ 2^d=16 := by
    interval_cases d <;> norm_num at a b ⊢ <;> omega
  have more' := more pair.1
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)] at more'
  have strong : 189*(2^j*z)≤F*200 := by exact_mod_cast more'
  rw [pair.1] at strong
  rw [pair.2] at high
  omega

#print axioms bov_exclude

end FiveSeedForest
