import RanunculusHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ranunculus_radius {c : ℤ} (ap : A≤2^L) (cp : c.natAbs≤2^L)
    (bp : 3≤b) (bound : 16*k≤17*2^b) :
    let R := 6*2^(b+L)
    16≤R ∧ A≤R ∧ 2*k≤R ∧ 4*(3*(A:ℤ)-c*k).natAbs<R := by
  intro R
  have hi := Nat.pow_le_pow_right (by decide : 0<2) bp
  have hi' := Nat.mul_le_mul_right (2^L) hi
  have lp : 0<2^L := by positivity
  have lo := Nat.le_mul_of_pos_right (2^b) lp
  have le := Nat.mul_le_mul_right k cp
  have bd := Nat.mul_le_mul_left (2^L) bound
  rw [mul_left_comm (2^L) 16,mul_left_comm (2^L) 17,mul_comm (2^L) (2^b)] at bd
  have sub := Int.natAbs_sub_le (3*(A:ℤ)) (c*k)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    show (3:ℤ).natAbs=3 by decide] at sub
  unfold R
  rw [pow_add]
  omega

theorem ranunculus_log (p : ℕ) : Nat.log 2 (6*2^p)≤p+2 := by
  have high : 6*2^p<2^(p+3) := by
    rw [pow_add,mul_comm (2^p)]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) high)

theorem ranunculus_poly (sp : 0<s) (bound : s^4<2^44*(6*2^p)^7) :
    4*Nat.log 2 s<63+7*p := by
  have hi := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 sp.ne') 4).trans_lt bound
  rw [←pow_mul,mul_pow,←pow_mul,←mul_assoc] at hi
  have cap := Nat.mul_lt_mul_of_pos_right
    (by decide : 2^44*6^7<2^63) (by positivity : 0<2^(p*7))
  rw [←pow_add] at cap
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (hi.trans cap)
  omega

#print axioms ranunculus_radius
#print axioms ranunculus_log
#print axioms ranunculus_poly

end FiveSeedForest
