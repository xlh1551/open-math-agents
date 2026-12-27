import AlyssumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem aly_tail_boundary {B D : ℕ} (bp : 0<B) (bd : B≤D) :
    (∑ p∈Ioc B D, (1:ℚ)/(p:ℚ)^2)+(1:ℚ)/D≤(1:ℚ)/B := by
  induction D,bd using Nat.le_induction with
  | base => simp
  | succ D bd ih =>
    have split : Ioc B (D+1) = insert (D+1) (Ioc B D) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    have fresh : D+1∉Ioc B D := fun h => Nat.not_succ_le_self D (mem_Ioc.mp h).2
    rw [split, sum_insert fresh, Nat.cast_add, Nat.cast_one]
    have dp : (0:ℚ)<D := by exact_mod_cast lt_of_lt_of_le bp bd
    have next : (0:ℚ)<(D:ℚ)+1 := by positivity
    have cmp : (1:ℚ)/((D:ℚ)+1)^2≤(1:ℚ)/((D:ℚ)*((D:ℚ)+1)) := by
      apply one_div_le_one_div_of_le (mul_pos dp next)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) next.le
    have step : (1:ℚ)/((D:ℚ)*((D:ℚ)+1))+(1:ℚ)/((D:ℚ)+1)=(1:ℚ)/D := by
      field_simp [ne_of_gt dp, ne_of_gt next]
      ring
    linarith

theorem aly_tail {B D : ℕ} (bp : 0<B) :
    ∑ p∈Ioc B D, (1:ℚ)/(p:ℚ)^2≤(1:ℚ)/B := by
  by_cases bd : B≤D
  · have nonneg : (0:ℚ)≤1/(D:ℚ) := by positivity
    exact (le_add_of_nonneg_right nonneg).trans (aly_tail_boundary bp bd)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge bd), sum_empty]
    positivity

#print axioms aly_tail_boundary
#print axioms aly_tail

end FiveSeedForest
