import AlnusAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Adapt the finite second moment in ZephyrSum and ZephyrSift to square boxes,
-- an arbitrary family of prime sets and a uniform correlation error.
theorem aln_double (D : Finset (Finset ℕ)) (f : Finset ℕ → ℕ×ℕ → ℚ) (N : ℕ) :
    ∑ z∈alnBox N,(∑ A∈D,f A z)^2 =
      ∑ A∈D,∑ B∈D,∑ z∈alnBox N,f A z*f B z := by
  have row (z : ℕ×ℕ) : (∑ A∈D,f A z)^2 = ∑ A∈D,∑ B∈D,f A z*f B z := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [sum_congr rfl (fun z (_ : z∈alnBox N) => row z),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem aln_total (D : Finset (Finset ℕ)) (g : Finset ℕ → ℚ) (N : ℕ) (err : ℚ) :
    ∑ A∈D,∑ B∈D,((if A=B then (N:ℚ)^2*g A else 0)+err) =
      (N:ℚ)^2*(∑ A∈D,g A)+(D.card:ℚ)^2*err := by
  have row (A : Finset ℕ) (ha : A∈D) :
      ∑ B∈D,((if A=B then (N:ℚ)^2*g A else 0)+err) =
        (N:ℚ)^2*g A+D.card*err := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp [ha]
  rw [sum_congr rfl row,sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem aln_receive {D : Finset (Finset ℕ)} {f : Finset ℕ → ℕ×ℕ → ℚ}
    {g : Finset ℕ → ℚ} {N : ℕ} {err : ℚ} {W : Finset (ℕ×ℕ)}
    (pair : ∀ A∈D, ∀ B∈D, (∑ z∈alnBox N,f A z*f B z) ≤
      (if A=B then (N:ℚ)^2*g A else 0)+err)
    (sub : W⊆alnBox N) (safe : ∀ z∈W, ∀ A∈D, f A z=g A) :
    (W.card:ℚ)*(∑ A∈D,g A)^2 ≤ (N:ℚ)^2*(∑ A∈D,g A)+(D.card:ℚ)^2*err := by
  calc
    _ = ∑ _z∈W,(∑ A∈D,g A)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ z∈W,(∑ A∈D,f A z)^2 :=
      sum_congr rfl fun z hz => congrArg (·^2) (sum_congr rfl (safe z hz)).symm
    _ ≤ ∑ z∈alnBox N,(∑ A∈D,f A z)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ A∈D,∑ B∈D,∑ z∈alnBox N,f A z*f B z := aln_double D f N
    _ ≤ _ := (sum_le_sum fun A ha => sum_le_sum fun B hb => pair A ha B hb).trans_eq
      (aln_total D g N err)

#print axioms aln_double
#print axioms aln_total
#print axioms aln_receive

end FiveSeedForest
