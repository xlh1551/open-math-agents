import ZephyrSum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_sift {A B : Finset ℕ} {a : ℕ → ℚ} {F : ℕ → ℕ → ℚ}
    (sub : A⊆range N) (le : B.card≤D) (good : ∀x∈A, ∀b∈B,F b x=a b)
    (corr : ∀b∈B,∀c∈B, (∑ x∈range N,F b x*F c x) ≤
      (if b=c then (N:ℚ)*a b else 0)+(D:ℚ)^2) :
    (A.card:ℚ)*(∑ b∈B,a b)^2 ≤ (N:ℚ)*(∑ b∈B,a b)+(D:ℚ)^4 := by
  apply le_trans _ (zephyr_mean_square le corr)
  calc
    _ = ∑ _x∈A,(∑b∈B,a b)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ x∈A,(∑b∈B,F b x)^2 :=
      sum_congr rfl fun x hx => congrArg (·^2) (sum_congr rfl (good x hx)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

def ZephyrAvoids (g x p : ℕ) : Prop := x%p≠0 ∧ (x*4+g)%p≠4

theorem zephyr_value (hb : Squarefree b)
    (ok : ∀p∈b.primeFactors,ZephyrAvoids g x p) :
    zephyrForm b.primeFactors g x = zephyrMass b := by
  unfold zephyrForm zephyrMass
  calc
    _ = ∏p∈b.primeFactors, (2:ℚ)/p := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨left,right⟩ := ok p hp
      simp [zephyrWeight,zephyrMark,zephyrDelta,left,right]
    _ = _ := by
      rw [prod_div_distrib,prod_const,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hb]

#print axioms zephyr_sift
#print axioms zephyr_value

end FiveSeedForest
