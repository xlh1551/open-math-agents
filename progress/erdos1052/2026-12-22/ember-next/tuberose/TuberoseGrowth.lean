import TuberoseScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_growth {K : ℕ} (large : 13500000≤K) (r : ℕ) :
    33^r*(18*r+K)≤K*40^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ 33^r*40*(18*r+K) := by
        rw [mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_right_comm,←mul_assoc K];exact Nat.mul_le_mul_right _ ih

theorem tuberose_long (cap : l≤(S m).card) (mb : m≤b) (bl : b≤L)
    (cost : s≤l*(18*(L-m)+13500000)) (charge : ∀ n, 33^n*(S n).card≤2^23*40^n) :
    33^b*s≤((13500000+18*(L-b))*2^23)*40^b := by
  let K := 13500000+18*(L-b)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le mb
  have prod := Nat.mul_le_mul ((Nat.mul_le_mul_left (33^m) cap).trans (charge m))
    (tuberose_growth (K:=K) (by unfold K;omega) r)
  change 33^b*s≤(K*2^23)*40^b
  apply (Nat.mul_le_mul_left (33^b) cost).trans
  rw [show 18*(L-m)+13500000=18*r+K by unfold K;omega,hr,pow_add,pow_add,
    mul_mul_mul_comm (33^m),mul_comm K,mul_mul_mul_comm (2^23)]
  exact prod

#print axioms tuberose_growth
#print axioms tuberose_long

end FiveSeedForest
