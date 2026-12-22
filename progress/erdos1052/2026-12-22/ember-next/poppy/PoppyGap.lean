import PoppyWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem poppy_distinct (lt : x<y) : x^2+y≤y^2 := by
  have a := Nat.mul_le_mul_left y (show x+1≤y from lt)
  have b := Nat.mul_le_mul_left x lt.le
  nlinarith only [a,b]

theorem poppy_gap (eq : x^2+B=y^2+C) (small : B<x) (other : C<x) : x=y := by
  rcases lt_trichotomy x y with lt|same|gt
  · have := poppy_distinct lt;omega
  · exact same
  have := poppy_distinct gt;omega

theorem poppy_shift (first : x^2+B=V+q^2)
    (second : y^2+C=K^2*V+q^2) (kp : 1≤K) (oy : y%2=1)
    (low : B<H) (high : C<H) (cap : q^2≤H) (big : K*(2*H)≤x) :
    K*x=y ∧ K%2=1 := by
  have k2 : 1≤K^2 := Nat.one_le_pow _ _ kp
  have bh := Nat.mul_lt_mul_of_pos_left low (show 0<K^2 by omega)
  have qh := Nat.mul_le_mul_left (K^2) cap
  have h := Nat.mul_le_mul_right H k2
  rw [one_mul] at h
  have up : 2*(K^2*H)≤K*x := by
    apply le_trans _ (Nat.mul_le_mul_left _ big)
    exact le_of_eq (by ring)
  have link : (K*x)^2+(K^2*B+q^2)=y^2+(K^2*q^2+C) := by
    nlinarith only [second,congrArg (K^2*·) first]
  have eq := poppy_gap link (by omega) (by omega)
  refine ⟨eq,?_⟩
  rw [←eq,Nat.mul_mod] at oy
  by_contra no
  rw [show K%2=0 by omega] at oy
  omega

#print axioms poppy_distinct
#print axioms poppy_gap
#print axioms poppy_shift

end FiveSeedForest
