import UrsiniaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_deficit (H : Sweetpea e d j h u g m q) (bd : 16*q<9*2^m) :
    2*(2^j-d)<3*2^(j-h) := by
  by_contra! far
  have sc := H.scale
  have grade := H.grade
  have ha := H.lower.ha
  have sp := H.lower.split
  have gap := H.gap
  have deep : 2≤m := by omega
  have key : 2^u*(2^(j-h))^2=2^j*2^(m-2) := by
    rw [←pow_mul,←pow_add,←pow_add,show u+(j-h)*2=j+(m-2) by omega]
  have cmp := Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left far 2)
  rw [mul_pow,mul_pow,show (3:ℕ)^2=9 by decide,show (2:ℕ)^2=4 by decide,
    mul_left_comm (2^u) 9,mul_left_comm (2^u) 4,key] at cmp
  have main := H.lower.first
  have top := Nat.mul_le_mul_right q H.lower.below.le
  rw [show 2^m=2^(m-2)*4 by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel deep]] at bd
  have high := Nat.mul_le_mul_left (2^j) bd.le
  rw [mul_left_comm (2^j) 16,mul_left_comm (2^j) 9,←mul_assoc (2^j) _ 4] at high
  omega

#print axioms ursinia_deficit

end FiveSeedForest
