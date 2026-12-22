import MimosaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_size (size : A≤2^p) (top : q<2^m)
    (lt : u<2*m) (val : A*q=1+z) (cap : C≤(1+z)^2+2^u*A^2)
    (room : 3*p+2*m+2≤l) : 2*(A*C)<2^l := by
  have sq := Nat.pow_lt_pow_left top (by decide : (2:ℕ)≠0)
  rw [←pow_mul,mul_comm m 2] at sq
  have small := Nat.pow_lt_pow_right (by decide : 1<2) lt
  have high : q^2+2^u<2^(2*m+1) := by rw [pow_succ (2:ℕ) (2*m)];omega
  have low := Nat.pow_le_pow_left size 3
  rw [←pow_mul,mul_comm p 3] at low
  rw [←val] at cap
  have est : A*C≤A^3*(q^2+2^u) := by
    apply (Nat.mul_le_mul_left A cap).trans
    exact le_of_eq (by ring)
  have cmp := (est.trans (Nat.mul_le_mul_right _ low)).trans_lt
    (Nat.mul_lt_mul_of_pos_left high (by positivity))
  have twice := Nat.mul_lt_mul_of_pos_left cmp (by decide : 0<2)
  rw [←pow_add,←pow_succ',show 3*p+(2*m+1)+1=3*p+2*m+2 by omega] at twice
  exact twice.trans_le (Nat.pow_le_pow_right (by decide) room)

theorem mim_three (a : A%15=1) (odd : Odd u)
    (shape : z+C=1+z^2+2^u*A^2) (c : (A*C)%15=1) : False := by
  have am : A%3=1 := by omega
  have cm : (A*C)%3=1 := by omega
  rw [Nat.mul_mod,am,one_mul,Nat.mod_mod] at cm
  have eq := congrArg (· % 3) shape
  rw [Nat.add_mod,cm,Nat.add_mod (1+z^2),Nat.add_mod 1,Nat.pow_mod z,
    Nat.mul_mod,sweetpea_two odd,Nat.pow_mod A,am] at eq
  have := Nat.mod_lt z (by decide : 0<3)
  interval_cases z%3 <;> norm_num at eq

#print axioms mim_size
#print axioms mim_three

end FiveSeedForest
