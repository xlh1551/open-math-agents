import KaleTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P W Z J : ℤ}

theorem kale_normalize (low : H≤N) (high : N<2*H) :
    ∃ n : ℕ, 256≤n ∧ n≤511 ∧ n*H≤256*N ∧ 256*N≤(n+1)*H := by
  have hp : 0<H := by omega
  refine ⟨256*N/H,(Nat.le_div_iff_mul_le hp).mpr (by omega),?_,Nat.div_mul_le_self _ _,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le

theorem kale_scaled (k : ℕ) (ip : 0 < i) (low : n*H≤256*N) (high : 256*N≤(n+1)*H)
    (id : R*H^i=256*D) :
    k*n^i*D≤256^(i-1)*(k*N^i*R) ∧ 256^(i-1)*(k*N^i*R)≤k*(n+1)^i*D := by
  have lo := Nat.mul_le_mul_left (k*R) (Nat.pow_le_pow_left low i)
  have hi := Nat.mul_le_mul_left (k*R) (Nat.pow_le_pow_left high i)
  rw [mul_pow,mul_pow,show (256:ℕ)^i=256^(i-1)*256 by
    rw [←pow_succ,Nat.sub_add_cancel ip]] at lo hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<256)
    nlinarith only [lo,congrArg (fun y : ℕ => k*n^i*y) id]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<256)
  nlinarith only [hi,congrArg (fun y : ℕ => k*(n+1)^i*y) id]

theorem kale_floor (dp : 0<D) (mp : 0<M)
    (low : a*D≤M*C) (high : M*C≤b*D)
    (err : |P*(D:ℤ)-(C:ℤ)|≤(E:ℤ)*D) :
    ((a/M : ℕ):ℤ)-E≤P ∧ P≤((b/M : ℕ):ℤ)+E := by
  have hit := abs_le.mp err
  have lo := (Nat.mul_le_mul_right D (Nat.div_mul_le_self a M)).trans low
  have hi := high.trans_lt
    (Nat.mul_lt_mul_of_pos_right ((Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self (b/M))) dp)
  rw [mul_comm (a/M),mul_assoc] at lo
  rw [mul_comm (b/M+1),mul_assoc] at hi
  have l : ((a/M : ℕ):ℤ)*D≤(C:ℤ) := by exact_mod_cast Nat.le_of_mul_le_mul_left lo mp
  have r : (C:ℤ)<(((b/M : ℕ):ℤ)+1)*D := by
    exact_mod_cast lt_of_mul_lt_mul_left hi (Nat.zero_le _)
  have pos : (0:ℤ)<D := by exact_mod_cast dp
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [sub_mul]
    omega
  by_contra! more
  have t := mul_le_mul_of_nonneg_right (show ((b/M : ℕ):ℤ)+1+E≤P by omega) pos.le
  rw [add_mul] at t
  omega

#print axioms kale_normalize
#print axioms kale_scaled
#print axioms kale_floor

end FiveSeedForest
