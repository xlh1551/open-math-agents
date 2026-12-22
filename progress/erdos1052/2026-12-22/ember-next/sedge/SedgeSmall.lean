import SedgeWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_small (tp : 0<T) (kp : 0<k) (small : 16*N^4≤H) (rad : R^4≤H*T^2) :
    (H^(2*k)*(N^(k-1)*R*(T+1)^(k-1)))^4 ≤ H^(9*k)*T^(4*k-2) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' kp
  have a : (N*(T+1))^4≤H*T^4 := by
    calc
      _ ≤ (N*(2*T))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = 16*N^4*T^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ small
  rw [show l+1-1=l by omega,show 4*(l+1)-2=4*l+2 by omega]
  calc
    _ = H^(8*(l+1))*R^4*((N*(T+1))^4)^l := by
      rw [←pow_mul (N*(T+1)),mul_pow N (T+1)];ring
    _ ≤ H^(8*(l+1))*(H*T^2)*(H*T^4)^l :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ rad) (Nat.pow_le_pow_left a l)
    _ = _ := by ring

theorem sedge_scaled (big : 16≤H) (kp : 0<k) (mul : A≤H)
    (upper : X^4≤H^2*T^(4*k-1)) :
    (2*(A^(2*k-1)*X))^4≤H^(9*k)*T^(4*k-1) := by
  have hp : 0<H := by omega
  calc
    _ = 16*(A^(2*k-1))^4*X^4 := by ring
    _ ≤ H*(H^(2*k-1))^4*(H^2*T^(4*k-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul big (Nat.pow_le_pow_left (Nat.pow_le_pow_left mul _) _)) upper
    _ = H^(1+(2*k-1)*4+2)*T^(4*k-1) := by rw [pow_add H (1+_),pow_add H 1,pow_one,pow_mul];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))

#print axioms sedge_small
#print axioms sedge_scaled

end FiveSeedForest
