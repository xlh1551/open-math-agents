import AmaryllisPoint
import AmaryllisColumn

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M B A : ℕ}

theorem amy_step (big : 4≤B) (cover : ∀ p : ℕ,p.Prime → p≤B → p∣M)
    (prev : ∀ k<A, (∑ n∈Icc 1 k,amyF M n) ≤ 2*(k:ℚ)) :
    (∑ n∈Icc 1 A,(amyF M n-1)) ≤ 4*(A:ℚ)/B := by
  have le := sum_le_sum (s:=Icc 1 A) (fun _ hn => amy_point cover (mem_Icc.mp hn).2)
  rw [sum_comm] at le
  apply le.trans
  calc
    _ ≤ ∑ p∈Ioc B A,((1:ℚ)/(p:ℚ)^2)*(4*(A:ℚ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨l,u⟩ := mem_Ioc.mp hp
      exact amy_column (by omega : 0<p) (prev _ (Nat.div_lt_self (by omega) (by omega)))
    _ ≤ (1/(B:ℚ))*(4*(A:ℚ)) := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (aly_tail (by omega)) (by positivity)
    _ = _ := by ring

theorem amy_mean (A : ℕ) (big : 4≤B) (cover : ∀ p : ℕ,p.Prime → p≤B → p∣M) :
    (∑ n∈Icc 1 A,(amyF M n-1)) ≤ 4*(A:ℚ)/B ∧
      (∑ n∈Icc 1 A,amyF M n) ≤ 2*(A:ℚ) := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    have bound := amy_step (A:=A) big cover (fun k hk => (ih k hk).2)
    refine ⟨bound,?_⟩
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at bound
    have low : (4:ℚ)≤B := by exact_mod_cast big
    have small : 4*(A:ℚ)/B≤A := by
      apply (div_le_iff₀ (by linarith : 0<(B:ℚ))).mpr
      rw [mul_comm (A:ℚ)]
      exact mul_le_mul_of_nonneg_right low (by positivity)
    linarith only [bound,small]

#print axioms amy_step
#print axioms amy_mean

end FiveSeedForest
