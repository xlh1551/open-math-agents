import OreganoSlack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_small (tp : 0<T) (big : 7≤k) (hp : 0<H) (small : (16*N^4)^2≤H)
    (rad : R^4≤H^2*T^2) (two : (2*W)^4≤H^2) :
    (2*W*H^(2*k)*(N^(k-1)*R*(T+1)^(k-1)))^4 ≤ H^(9*k)*T^(4*k-2) := by
  have a := oregano_factor tp big hp small
  calc
    _ = (2*W)^4*H^(8*k)*R^4*((N*(T+1))^4)^(k-1) := by
      rw [←pow_mul (N*(T+1)),mul_pow N (T+1)];ring
    _ ≤ H^2*H^(8*k)*(H^2*T^2)*(H^(k-4)*(T^4)^(k-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ two) rad) a
    _ = H^(2+8*k+2+(k-4))*T^(2+4*(k-1)) := by
      rw [pow_add H _ (k-4),pow_add H (2+8*k) 2,pow_add H 2 (8*k),pow_add T 2 (4*(k-1)),pow_mul T 4 (k-1)];ring
    _ = _ := by rw [show 2+8*k+2+(k-4)=9*k by omega,show 2+4*(k-1)=4*k-2 by omega]

theorem oregano_scaled (big : 16≤H) (kp : 7≤k) (mul : A≤H)
    (upper : X^4≤H^7*T^(4*k-1)) :
    (2*(A^(2*k-1)*X))^4≤H^(9*k)*T^(4*k-1) := by
  have hp : 0<H := by omega
  calc
    _ = 16*(A^(2*k-1))^4*X^4 := by ring
    _ ≤ H*(H^(2*k-1))^4*(H^7*T^(4*k-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul big (Nat.pow_le_pow_left (Nat.pow_le_pow_left mul _) _)) upper
    _ = H^(1+(2*k-1)*4+7)*T^(4*k-1) := by rw [pow_add H (1+_),pow_add H 1,pow_one,pow_mul];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))

#print axioms oregano_small
#print axioms oregano_scaled

end FiveSeedForest
