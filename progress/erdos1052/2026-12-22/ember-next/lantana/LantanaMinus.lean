import LantanaPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_minus (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v+1)^2) :
    2^t<q ∧ q<8*2^t ∧ (1≤v → q<4*2^t) ∧ (2≤v → q<2*2^t) ∧
    (v=0 → 4*2^t<q ∧ 2*q≤9*2^t) := by
  obtain ⟨cp,cl,pw⟩ := lantana_pow P
  have pos : 0<2^v := by positivity
  have top : 0<2^t := by positivity
  have h := Nat.pow_le_pow_left (show 2^v≤2^v+1 by omega) 2
  have i := Nat.pow_le_pow_left (show 2^v+1≤2*2^v by omega) 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [shape,pw,cp,Nat.mul_le_mul_left (2^m) h]
  · nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) i]
  · intro le
    have k : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 2*(2^v+1)≤3*2^v by omega) 2
    nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) cmp]
  · intro le
    have k : 4≤2^v := Nat.pow_le_pow_right (by decide : 0<2) le
    have cmp := Nat.pow_le_pow_left (show 4*(2^v+1)≤5*2^v by omega) 2
    nlinarith only [shape,pw,cl,top,Nat.mul_le_mul_left (2^m) cmp]
  intro eq
  rw [eq] at pw shape
  omega

#print axioms lantana_minus

end FiveSeedForest
