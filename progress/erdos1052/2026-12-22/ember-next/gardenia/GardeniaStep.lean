import GardeniaRegion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem gardenia_step (xp : 0<x) (yp : -1≤y) (cone : 2*y≤(q:ℤ)*x)
    (cap : q<2^k) (strong : 4*2^u<q^2)
    (wu : w≤u) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (lx : x.natAbs*2^i<2^b) :
    0<z ∧ 2*x≤(q:ℤ)*z ∧ z.natAbs*2^(i+w)<2^(b+k) := by
  have qp : 0<q := Nat.pos_of_ne_zero (by rintro rfl;norm_num at strong)
  have zp : 0<z := by
    apply pos_of_mul_pos_right _ (by positivity : 0≤(2:ℤ)^w)
    rw [←id]
    have qx : 0<(q:ℤ)*x := by positivity
    omega
  refine ⟨zp,?_,?_⟩
  · have bd : 4*(2:ℤ)^w<(q:ℤ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) wu)).trans_lt strong
    apply le_of_mul_le_mul_left _ (by positivity : 0<2*(2:ℤ)^w)
    nlinarith only [mul_lt_mul_of_pos_right bd xp,
      mul_le_mul_of_nonneg_left cone (by positivity : 0≤(q:ℤ)),congrArg (fun t => (q:ℤ)*t) id]
  have s : z.natAbs*2^w≤x.natAbs*2^k := by
    have cp : (q:ℤ)+1≤(2:ℤ)^k := by exact_mod_cast cap
    have bd : z*(2:ℤ)^w≤x*(2:ℤ)^k := by
      nlinarith only [id,yp,mul_le_mul_of_nonneg_left cp xp.le,show 1≤x by omega]
    have aux : (z.natAbs:ℤ)*2^w≤(x.natAbs:ℤ)*2^k := by
      rwa [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos zp,abs_of_pos xp]
    exact_mod_cast aux
  rw [pow_add,pow_add,mul_comm (2^i),←mul_assoc]
  exact (Nat.mul_le_mul_right _ s).trans_lt (by
    rw [mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right lx (by positivity))

#print axioms gardenia_step

end FiveSeedForest
