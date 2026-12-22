import LantanaShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure LantanaPower (t m v b C : ℕ) : Prop where
  total : t=m+2*v
  big : 7≤b
  bt : b≤t
  odd : b%2=1
  cc : C=2^(t-b)
  side : m=0 ∨ b=t

theorem lantana_pow (P : LantanaPower t m v b C) :
    0<C ∧ 128*C≤2^t ∧ 2^t=2^m*(2^v)^2 := by
  have big := P.big
  have bt := P.bt
  rw [P.cc]
  refine ⟨by positivity,?_,?_⟩
  · rw [show (128:ℕ)=2^7 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [P.total,mul_comm 2 v,pow_add,pow_mul]

theorem lantana_plus (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (vp : 1≤v) :
    2^t<4*q ∧ 128*q≤129*2^t ∧ (2≤v → 2^t<2*q) ∧
    (3≤v → 3*2^t+4≤4*q) ∧ (v=1 → 32*q≤9*2^t) := by
  obtain ⟨cp,cl,pw⟩ := lantana_pow P
  have v2 : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have low := Nat.pow_le_pow_left (show 2^v≤(2^v-1)*2 by omega) 2
  have high := Nat.pow_le_pow_left (show 2^v-1≤2^v by omega) 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) low]
  · nlinarith only [shape,cl,pw,Nat.mul_le_mul_left (2^m) high]
  · intro le
    have four : 4≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 3*2^v≤4*(2^v-1) by omega) 2
    nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) cmp,Nat.zero_le (2^t)]
  · intro le
    have eight : 8≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 7*2^v≤8*(2^v-1) by omega) 2
    nlinarith only [shape,cp,pw,Nat.mul_le_mul_left (2^m) cmp,Nat.zero_le (2^t)]
  intro eq
  rw [eq] at pw shape
  omega

#print axioms lantana_pow
#print axioms lantana_plus

end FiveSeedForest
