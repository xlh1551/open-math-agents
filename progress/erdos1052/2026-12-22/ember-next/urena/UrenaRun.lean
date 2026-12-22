import UrenaTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem urena_run (H : Urena D X w q P M E) (width : a≤w+4)
    (cp : 0<C) (cl : C≤2) (sl : s≤8)
    (sc : (2^a)^2*U=C*A^2*2^w) (lo : A*X≤2^a*D)
    (run : 2^b*(2^a*D-A*X)≤X) (size : 2*(2^a*D+A*X)≤s*2^a*X) :
    U<C*q ∧ 2*2^(a+b)*(C*q-U)≤s*C*2^w := by
  have pos := urena_close H (by positivity) cp sc lo
  have bound (i : ℕ) (ib : i≤b) (time : a+i≤w+4) :
      2*2^(a+i)*(C*q-U)≤s*C*2^w := by
    have shrink := (Nat.mul_le_mul_right (2^a*D-A*X)
      (Nat.pow_le_pow_right (by decide : 0<2) ib)).trans run
    have cut : 2*C*2^a*2^i≤2^(w+6) := by
      rw [mul_assoc (2*C),←pow_add,show w+6=2+(w+4) by omega,pow_add 2 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) time)
    rw [pow_add,←mul_assoc 2 (2^a) (2^i)]
    exact urena_transfer H (by positivity) (Nat.add_sub_of_le pos.le) sc
      (urena_pair lo shrink size) cut
  have ok : a+b≤w+4 := by
    by_contra! no
    have hit := bound (w+4-a) (by omega) (by omega)
    rw [Nat.add_sub_of_le width,pow_add] at hit
    have h := Nat.le_mul_of_pos_right (2*(2^w*2^4)) (by omega : 0<C*q-U)
    have high := Nat.mul_le_mul_right (2^w) (Nat.mul_le_mul sl cl)
    have : 0<2^w := by positivity
    omega
  exact ⟨pos,bound b le_rfl ok⟩

theorem urena_eight (H : Urena D X w q P M E) (width : a≤w+4)
    (cp : 0<C) (cl : C≤2) (sc : (2^a)^2*U=C*A^2*2^w)
    (lo : A*X≤2^a*D) (run : 2^b*(2^a*D-A*X)≤X) :
    U<C*q ∧ 2^(a+b)*(C*q-U)≤4*C*2^w := by
  have big := Nat.mul_le_mul_left (2^a) H.hi.le
  have size : 2*(2^a*D+A*X)≤8*2^a*X := by nlinarith only [lo,big]
  obtain ⟨gt,lim⟩ := urena_run H width cp cl (by decide : 8≤8) sc lo run size
  refine ⟨gt,?_⟩
  nlinarith only [lim]

#print axioms urena_run
#print axioms urena_eight

end FiveSeedForest
