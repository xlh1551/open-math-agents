import LobeliaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ} {x y z : ℤ}

def MuWeight (P Q q k g : ℕ) : Prop :=
  P*q≤Q*2^k ∨ (P=2^g ∧ Q+1=P)

theorem mu_step (xp : 0<x) (yp : -1≤y) (cap : q<2^k)
    (id : (q:ℤ)*x-y=(2:ℤ)^u*z) (kg : 2*k=u+g) :
    (2:ℤ)^k*z≤(2:ℤ)^g*x := by
  have cp : (q:ℤ)+1≤(2:ℤ)^k := by exact_mod_cast cap
  have bd : (2:ℤ)^u*z≤(2:ℤ)^k*x := by
    nlinarith only [id,yp,mul_le_mul_of_nonneg_right cp xp.le,show 1≤x by omega]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℤ)^u)
  have sq : (2:ℤ)^k*2^k=(2:ℤ)^u*2^g := by rw [←pow_add,←two_mul,kg,pow_add]
  calc
    _ = (2:ℤ)^k*(2^u*z) := by ring
    _ ≤ 2^k*(2^k*x) := mul_le_mul_of_nonneg_left bd (by positivity)
    _ = _ := by rw [←mul_assoc,sq,mul_assoc]

theorem mu_gain (xp : 0<x) (zp : 0<z) (cap : q<2^k)
    (id : (q:ℤ)*x-y=(2:ℤ)^u*z)
    (back : (2:ℤ)^k*x≤(2:ℤ)^g*y) (weight : MuWeight P Q q k g) :
    z.natAbs*2^u*P≤x.natAbs*2^k*Q := by
  have goal : z*(2:ℤ)^u*P≤x*(2:ℤ)^k*Q := by
    rcases weight with h|⟨rfl,h⟩
    · have yp := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) back)
        (by positivity : (0:ℤ)≤2^g)
      have aux : (P:ℤ)*q≤(Q:ℤ)*2^k := by exact_mod_cast h
      nlinarith only [mul_le_mul_of_nonneg_right aux xp.le,
        mul_le_mul_of_nonneg_right (show (2:ℤ)^u*z≤(q:ℤ)*x by omega)
          (by positivity : (0:ℤ)≤P)]
    · have cp : (q:ℤ)≤(2:ℤ)^k := by exact_mod_cast cap.le
      have scale : (Q:ℤ)+1=(2:ℤ)^g := by exact_mod_cast h
      push_cast
      rw [show (Q:ℤ)=(2:ℤ)^g-1 by omega]
      nlinarith only [back,congrArg (fun a => a*(2:ℤ)^g) id,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp xp.le)
          (by positivity : (0:ℤ)≤2^g)]
  have aux : (z.natAbs:ℤ)*2^u*P≤(x.natAbs:ℤ)*2^k*Q := by
    rwa [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos zp,abs_of_pos xp]
  exact_mod_cast aux

#print axioms mu_step
#print axioms mu_gain

end FiveSeedForest
