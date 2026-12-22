import SileneLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem snowdrop_growth (r : ℕ) : 33^r*(12*r+484)≤484*40^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ 33^r*40*(12*r+484) := by
        rw [mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_right_comm,←mul_assoc 484];exact Nat.mul_le_mul_right _ ih

theorem snowdrop_short (ma : m≤a) (time : w=s/2) (small : w<a+(S m).card+m)
    (charge : ∀ n, 33^n*(S n).card≤2^23*40^n) :
    33^a*s≤(484*2^23)*40^a := by
  have up : 33^a*(S m).card≤2^23*40^a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ma
    rw [pow_add,pow_add,mul_right_comm _ (33^k),←mul_assoc]
    exact Nat.mul_le_mul (charge m) (Nat.pow_le_pow_left (by decide) k)
  have le : s≤4*a+2*(S m).card := by omega
  apply (Nat.mul_le_mul_left (33^a) le).trans
  rw [mul_add,mul_left_comm (33^a) 4,mul_left_comm (33^a) 2]
  have := quinoa_charge a
  omega

theorem snowdrop_long (cap : l≤(S m).card) (time : a=m+r) (cost : s≤l*(12*r+484))
    (charge : ∀ n, 33^n*(S n).card≤2^23*40^n) :
    33^a*s≤(484*2^23)*40^a := by
  have prod := Nat.mul_le_mul ((Nat.mul_le_mul_left (33^m) cap).trans (charge m))
    (snowdrop_growth r)
  apply (Nat.mul_le_mul_left (33^a) cost).trans
  rw [time,pow_add,pow_add,mul_mul_mul_comm (33^m),mul_comm 484,mul_mul_mul_comm (2^23)]
  exact prod

#print axioms snowdrop_growth
#print axioms snowdrop_short
#print axioms snowdrop_long

end FiveSeedForest
