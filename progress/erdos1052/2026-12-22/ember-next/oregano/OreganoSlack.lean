import OreganoApply

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_slack (big : 7≤k) (hp : 0<H) (small : (16*N^4)^2≤H) :
    (16*N^4)^(k-1)≤H^(k-4) := by
  have l := Nat.pow_le_pow_left small (k-1)
  rw [←pow_mul] at l
  have r := Nat.pow_le_pow_right hp (by omega : k-1≤(k-4)*2)
  have both := l.trans r
  rw [mul_comm 2, pow_mul,pow_mul H] at both
  exact le_of_not_gt (fun h => both.not_gt (Nat.pow_lt_pow_left h (by decide : 2≠0)))

theorem oregano_factor (tp : 0<T) (big : 7≤k) (hp : 0<H) (small : (16*N^4)^2≤H) :
    ((N*(T+1))^4)^(k-1)≤H^(k-4)*(T^4)^(k-1) := by
  have a : (N*(T+1))^4≤16*N^4*T^4 := by
    calc
      _ ≤ (N*(2*T))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by ring
  apply (Nat.pow_le_pow_left a (k-1)).trans
  rw [mul_pow (16*N^4)]
  exact Nat.mul_le_mul_right _ (oregano_slack big hp small)

#print axioms oregano_slack
#print axioms oregano_factor

end FiveSeedForest
