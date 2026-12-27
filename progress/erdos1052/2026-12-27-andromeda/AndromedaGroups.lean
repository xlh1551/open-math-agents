import AnagallisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem andm_linear (f : ℕ → ℚ) (fn : ∀ p,0≤f p) (S : Finset ℕ) :
    1+(∑ p∈S,f p) ≤ ∏ p∈S,(1+f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have fp := fn p
    have sn : 0≤∑ q∈S,f q := sum_nonneg fun q _ => fn q
    linarith only [mul_le_mul_of_nonneg_left ih (add_nonneg (by norm_num : (0:ℚ)≤1) fp),
      mul_nonneg fp sn]

theorem andm_chunk (f : ℕ → ℚ) (S : Finset ℕ) (sm : ∀ p∈S,f p≤1/4096)
    (enough : 1/32 ≤ ∑ p∈S,f p) :
    ∃ A⊆S, 1/32 ≤ (∑ p∈A,f p) ∧ (∑ p∈A,f p) ≤ 129/4096 := by
  induction S using Finset.induction_on with
  | empty => norm_num at enough
  | @insert p S hp ih =>
    by_cases h : 1/32 ≤ ∑ q∈S,f q
    · obtain ⟨A,sub,ha⟩ := ih (fun q hq => sm q (mem_insert_of_mem hq)) h
      exact ⟨A,sub.trans (subset_insert _ _),ha⟩
    refine ⟨insert p S,Subset.rfl,enough,?_⟩
    rw [sum_insert hp]
    linarith only [h,sm p (mem_insert_self p S)]

theorem andm_groups (f : ℕ → ℚ) (fn : ∀ p,0≤f p) (S : Finset ℕ)
    (sm : ∀ p∈S,f p≤1/4096) (k : ℕ) (enough : 129/4096*(k:ℚ) ≤ ∑ p∈S,f p) :
    (33/32:ℚ)^k ≤ ∏ p∈S,(1+f p) := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero]
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun p _ => fn p)) (andm_linear f fn S)
  | succ k ih =>
    rw [Nat.cast_succ] at enough
    have nk : 0≤(k:ℚ) := Nat.cast_nonneg _
    obtain ⟨A,sub,lo,hi⟩ := andm_chunk f S sm (by linarith only [enough,nk])
    have rest : 129/4096*(k:ℚ) ≤ ∑ p∈S \ A,f p := by
      have eq := sum_sdiff (f:=f) sub
      linarith only [enough,eq,hi]
    have gain : (33/32:ℚ) ≤ ∏ p∈A,(1+f p) := by linarith only [andm_linear f fn A,lo]
    rw [pow_succ, ←prod_sdiff sub]
    exact mul_le_mul (ih _ (fun p hp => sm p (mem_sdiff.mp hp).1) rest) gain
      (by norm_num) (prod_nonneg fun p _ => add_nonneg (by norm_num) (fn p))

#print axioms andm_linear
#print axioms andm_chunk
#print axioms andm_groups

end FiveSeedForest
