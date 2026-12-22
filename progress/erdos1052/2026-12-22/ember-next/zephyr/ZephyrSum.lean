import ZephyrPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_double (B : Finset ℕ) (F : ℕ → ℕ → ℚ) (N : ℕ) :
    ∑ x∈range N, (∑b∈B,F b x)^2 =
      ∑ b∈B, ∑ c∈B, ∑ x∈range N, F b x*F c x := by
  have row (x : ℕ) : (∑b∈B,F b x)^2 = ∑b∈B,∑c∈B,F b x*F c x := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [sum_congr rfl (fun x (_ : x∈range N) => row x),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem zephyr_total (B : Finset ℕ) (a : ℕ → ℚ) (N : ℕ) (le : B.card≤D) :
    ∑ b∈B, ∑ c∈B, ((if b=c then (N:ℚ)*a b else 0)+(D:ℚ)^2) ≤
      (N:ℚ)*(∑ b∈B, a b)+(D:ℚ)^4 := by
  have row (b : ℕ) (hb : b∈B) :
      ∑ c∈B, ((if b=c then (N:ℚ)*a b else 0)+(D:ℚ)^2) =
        (N:ℚ)*a b+B.card*(D:ℚ)^2 := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp [hb]
  rw [sum_congr rfl row,sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have cmp : (B.card:ℚ)≤D := by exact_mod_cast le
  calc
    _ = (B.card:ℚ)^2*(D:ℚ)^2 := by ring
    _ ≤ (D:ℚ)^2*(D:ℚ)^2 := by gcongr
    _ = _ := by ring

theorem zephyr_mean_square {B : Finset ℕ} {a : ℕ → ℚ} {F : ℕ → ℕ → ℚ}
    (le : B.card≤D)
    (corr : ∀b∈B,∀c∈B, (∑ x∈range N,F b x*F c x) ≤
      (if b=c then (N:ℚ)*a b else 0)+(D:ℚ)^2) :
    ∑ x∈range N, (∑b∈B,F b x)^2 ≤ (N:ℚ)*(∑ b∈B,a b)+(D:ℚ)^4 := by
  rw [zephyr_double]
  exact le_trans (sum_le_sum fun b hb => sum_le_sum fun c hc => corr b hb c hc)
    (zephyr_total B a N le)

#print axioms zephyr_double
#print axioms zephyr_total
#print axioms zephyr_mean_square

end FiveSeedForest
