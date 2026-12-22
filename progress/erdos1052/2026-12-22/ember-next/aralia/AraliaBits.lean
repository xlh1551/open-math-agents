import ZinniaForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_join (x : ℕ) (hy : y<2^k) :
    xyrisBits (2^k*x+y)=xyrisBits x+xyrisBits y := by
  induction k generalizing y with
  | zero => simp [show y=0 by omega,xyris_zero]
  | succ k ih =>
    rw [pow_succ'] at hy ⊢
    rw [mul_assoc]
    have step := ih (show y/2<2^k by omega)
    rcases (show y=2*(y/2) ∨ y=2*(y/2)+1 by omega) with ev|od
    · rw [ev,←mul_add,xyris_even,xyris_even,step]
    rw [od,←add_assoc,←mul_add,xyris_odd,xyris_odd,step,add_assoc]

theorem aralia_mod (x k : ℕ) : xyrisBits (x%2^k)≤xyrisBits x := by
  have t := aralia_join (x/2^k) (Nat.mod_lt x (by positivity : 0<2^k))
  rw [Nat.div_add_mod] at t
  omega

theorem aralia_ones (k : ℕ) : xyrisBits (2^k-1)=k := by
  have pos : 0<2^k := by positivity
  have lo := xyris_ones (show 0<1 by decide) k
  rw [one_mul] at lo
  exact le_antisymm (xyris_upper (by omega)) lo

theorem aralia_one (k : ℕ) : xyrisBits (2^k)=1 := by
  have t := xyris_pow k 1
  rw [mul_one] at t
  exact t.trans (aralia_ones 1)

theorem aralia_bit (lo : 2^a≤x) (hi : x<2^(a+1)) :
    xyrisBits x=xyrisBits (x-2^a)+1 := by
  rw [pow_succ] at hi
  have t := aralia_join 1 (show x-2^a<2^a by omega)
  rw [mul_one,Nat.add_sub_of_le lo,show xyrisBits 1=1 from aralia_one 0] at t
  omega

theorem aralia_odd (odd : x%2=1) : xyrisBits x=xyrisBits (x-1)+1 := by
  have e : x=2*(x/2)+1 := by omega
  rw [e,Nat.add_sub_cancel,xyris_odd,xyris_even]

#print axioms aralia_join
#print axioms aralia_mod
#print axioms aralia_ones
#print axioms aralia_one
#print axioms aralia_bit
#print axioms aralia_odd

end FiveSeedForest
