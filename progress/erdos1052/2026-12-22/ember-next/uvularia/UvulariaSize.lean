import UvulariaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_size (cp : 0<C) (low : C*2^(a-1)≤A*e)
    (val : (e:ℤ)*Δ=c*2^r+C*(q+X-3))
    (co : c.natAbs≤2^L) (ac : A≤2^L) (upper : q<2^m)
    (xv : X.natAbs≤2^m) (mp : 2≤m) (bm : L+m≤B) (bl : 2*L+r≤B) :
    2^(a-1)*Δ.natAbs<4*2^B := by
  have high := Nat.pow_le_pow_right (by decide : 0<2) mp
  have tail : ((q:ℤ)+X-3).natAbs<3*2^m := by omega
  have step := Int.natAbs_add_le (c*2^r) ((C:ℤ)*(q+X-3))
  rw [←val,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,
    show (2:ℤ).natAbs=2 by decide,Int.natAbs_mul,Int.natAbs_natCast] at step
  have p : A*(c.natAbs*2^r)≤2^B := by
    apply (Nat.mul_le_mul ac (Nat.mul_le_mul_right (2^r) co)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : A*((q:ℤ)+X-3).natAbs<3*2^B := by
    apply (Nat.mul_lt_mul_of_le_of_lt ac tail (by positivity : 0<2^L)).trans_le
    rw [mul_left_comm,←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bm)
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  calc
    _ = C*2^(a-1)*Δ.natAbs := by ring
    _ ≤ A*e*Δ.natAbs := Nat.mul_le_mul_right _ low
    _ ≤ A*(c.natAbs*2^r)+C*(A*((q:ℤ)+X-3).natAbs) := by
      rw [mul_assoc,mul_left_comm C,←mul_add]
      exact Nat.mul_le_mul_left _ step
    _ < C*(4*2^B) := by
      have := p.trans (Nat.le_mul_of_pos_left _ cp)
      have := Nat.mul_lt_mul_of_pos_left h cp
      nlinarith

#print axioms uvularia_size

end FiveSeedForest
