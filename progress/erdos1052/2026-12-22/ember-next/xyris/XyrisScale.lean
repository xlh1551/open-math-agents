import XyrisBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xyris_gain (H : PeonyLower e d a h u q)
    (bits : xyrisBits (2^a-d)≤N) (seven : 7≤d) (near : (2^a-d)*2^h≤2*2^a) :
    6*h≤N*(N+1)+e+u+8 := by
  have first := H.first
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,mul_zero] at first;omega
  have pos := Nat.mul_pos qp (Nat.sub_pos_of_lt H.below)
  have bd := xyris_width _ pos (violet_cap H seven near) near H.split
  have := xyris_budget H bits
  have := H.split
  omega

theorem xyris_scale (lo : 11≤s) : 2048*(s-10)≤2^s := by
  induction s,lo using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ];omega

theorem xyris_narrow (gap : u^2<(2*e-u)*(s-10)) (se : 2^s≤e) :
    11≤s ∧ 2048≤e ∧ 32*u<e := by
  have sl : 11≤s := by
    by_contra! no
    rw [show s-10=0 by omega,mul_zero] at gap
    omega
  have bound := (xyris_scale sl).trans se
  have lo : 2048≤e := by omega
  refine ⟨sl,lo,?_⟩
  by_contra! high
  have larger := Nat.pow_le_pow_left high 2
  have cmp := gap.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le (2*e) u))
  nlinarith only [larger,cmp,Nat.mul_le_mul_left e bound]

theorem xyris_size (gap : u^2<(2*e-u)*(s-10)) (se : 2^s≤e)
    (gain : 6*h≤N*(N+1)+e+u+8) (fail : e+15<4*h+s) :
    e+32≤2*N*(N+1)+2*u+3*s ∧ 1917*e+4096<4096*N*(N+1) ∧
      4*e<9*N^2 := by
  obtain ⟨sl,lo,small⟩ := xyris_narrow gap se
  have bound := (xyris_scale sl).trans se
  rw [mul_assoc 2 N,mul_assoc 4096 N]
  have strong : 1917*e+4096<4096*(N*(N+1)) := by omega
  have big : 20≤N := by
    by_contra! low
    have := Nat.mul_le_mul (show N≤19 by omega) (show N+1≤20 by omega)
    omega
  refine ⟨by omega,strong,?_⟩
  nlinarith only [strong,Nat.mul_le_mul_left N big,Nat.zero_le N]

#print axioms xyris_gain
#print axioms xyris_scale
#print axioms xyris_narrow
#print axioms xyris_size

end FiveSeedForest
