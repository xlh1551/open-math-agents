import SycamoreCubic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_size (val : A*q=T+1) (qp : q<2^m) (ap : 0<A) (size : A≤2^p)
    (scale : 2*m=u+g) :
    ∃ R : ℕ, R+A*T=A*(1+T^2+A^2*2^u) ∧ 0<R ∧ R≤2^((3*p+u+g)+1) := by
  let Z := 1+T^2+A^2*2^u
  have lt : T<Z := by
    by_cases zero : T=0
    · unfold Z;omega
    have sq := Nat.le_mul_of_pos_right T (show 0<T by omega)
    unfold Z;rw [pow_two T];omega
  have cost : 1+T^2≤A^2*2^(u+g) := by
    calc
      _ ≤ (A*q)^2 := by rw [val];nlinarith
      _ ≤ _ := by
        rw [mul_pow,←scale,mul_comm 2 m,pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qp.le _)
  have add := Nat.mul_le_mul_left (A^2) (Nat.pow_le_pow_right (by decide : 0<2)
    (show u≤u+g by omega))
  have hi : Z≤2*(A^2*2^(u+g)) := by unfold Z;omega
  refine ⟨A*Z-A*T,Nat.sub_add_cancel (Nat.mul_le_mul_left _ lt.le),
    Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left lt ap),?_⟩
  apply (Nat.sub_le _ _).trans
  apply (Nat.mul_le_mul_left A hi).trans
  calc
    _ = A^3*2^(u+g)*2 := by ring
    _ ≤ (2^p)^3*2^(u+g)*2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 3))
    _ = _ := by rw [←pow_mul,←pow_add,←pow_succ,mul_comm p 3,add_assoc (3*p) u g]

#print axioms sycamore_size

end FiveSeedForest
