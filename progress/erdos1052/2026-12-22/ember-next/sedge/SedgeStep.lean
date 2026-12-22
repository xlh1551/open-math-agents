import SedgeScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

/-- Multiplication by powers of U−1 uses two neighbouring shifts. -/
theorem sedge_step (H : SedgeBox (T+1) R N k α h) (len : t≤N) (i b : ℕ) (hb : b≤1) :
    ∃ z : ℤ, (T:ℤ)^t*α*(R:ℤ)^b*((T+1:ℕ):ℤ)^i ≡ z [ZMOD ((T+1:ℕ):ℤ)^k] ∧
      (N-t)*(N^i*z.natAbs)≤N*(h*(N^(k-1)*R*(T+1)^(k-1))) := by
  induction t generalizing i with
  | zero =>
    obtain ⟨z,eq,sz⟩ := H i b hb
    rw [pow_zero,one_mul,Nat.sub_zero]
    exact ⟨z,eq,Nat.mul_le_mul_left _ sz⟩
  | succ t ih =>
    obtain ⟨x,l,bx⟩ := ih (by omega) (i+1)
    obtain ⟨y,r,by'⟩ := ih (by omega) i
    refine ⟨x-y,?_,?_⟩
    · have eq := l.sub r
      rw [show (T:ℤ)^(t+1)*α*(R:ℤ)^b*((T+1:ℕ):ℤ)^i =
          (T:ℤ)^t*α*(R:ℤ)^b*((T+1:ℕ):ℤ)^(i+1) -
            (T:ℤ)^t*α*(R:ℤ)^b*((T+1:ℕ):ℤ)^i by push_cast;ring]
      exact eq
    let A := h*(N^(k-1)*R*(T+1)^(k-1))
    have np : 0<N := by omega
    rw [pow_succ',mul_assoc N] at bx
    change (N-t)*(N*(N^i*x.natAbs))≤N*A at bx
    rw [mul_left_comm] at bx
    have base := Nat.le_of_mul_le_mul_left bx np
    have sub : (x-y).natAbs≤x.natAbs+y.natAbs := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le x (-y)
    have aux : (N-t)*(N^i*(x-y).natAbs)≤(N+1)*A := by
      apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub)).trans
      rw [mul_add,mul_add,add_mul,one_mul]
      rw [add_comm (N*A)]
      exact Nat.add_le_add base by'
    have shrink : (N-(t+1))*(N+1)≤(N-t)*N := by
      rw [show N-t=N-(t+1)+1 by omega,mul_add,add_mul,mul_one,one_mul]
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<N-t by omega)
    rw [mul_left_comm (N-t),←mul_assoc (N-t) N]
    exact (Nat.mul_le_mul_left _ aux).trans
      (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ shrink)

theorem sedge_power (H : SedgeBox (T+1) R N k α h) (np : 0<N) (len : 2*n≤N) :
    SedgeBox (T+1) R N k ((T:ℤ)^n*α) (2*h) := by
  intro i b hb
  obtain ⟨z,eq,sz⟩ := sedge_step H (show n≤N by omega) i b hb
  refine ⟨z,eq,?_⟩
  apply Nat.le_of_mul_le_mul_left _ np
  apply (Nat.mul_le_mul_right _ (show N≤2*(N-n) by omega)).trans
  rw [mul_assoc 2,mul_assoc 2,mul_left_comm N 2]
  exact Nat.mul_le_mul_left 2 sz

#print axioms sedge_step
#print axioms sedge_power

end FiveSeedForest
