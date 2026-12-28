import Torilis53Supplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p r s : ℕ} {S T : Finset ℕ}

/-- The fixed shifts spend every support charge except one at 17. -/
theorem trx_spent : ∀ s ∈ crlLabels 53,
    s ^ fmtGet tmxL23.1 s ∣ 17 * (∏ q ∈ tlxT.toFinset, (q+1)) ∧
    (s ≠ 17 → s ^ fmtGet tmxL23.1 s ∣ ∏ q ∈ tlxT.toFinset, (q+1)) := by
  decide +kernel

theorem trx_budget (vector : chvVector T 53 = tmxL23.1)
    (inside : tlxT.toFinset ⊆ T) (sm : s ∈ crlLabels 53)
    (paid : s ∣ shiftProduct (T \ tlxT.toFinset)) :
    s = 17 ∧ ¬17*s ∣ shiftProduct (T \ tlxT.toFinset) := by
  have pr : ∀ p ∈ crlLabels 53, p.Prime := by decide
  have split : shiftProduct (T \ tlxT.toFinset) * shiftProduct tlxT.toFinset = shiftProduct T :=
    prod_sdiff (f := fun q : ℕ => q+1) inside
  have cap : ¬s ^ (fmtGet tmxL23.1 s + 1) ∣ shiftProduct T := by
    rw [←vector, fmt_get _ sm]
    intro div
    have pos : 0 < shiftProduct T := prod_pos (fun _ _ => Nat.succ_pos _)
    exact (Nat.not_succ_le_self _) (((pr s sm).pow_dvd_iff_le_factorization pos.ne').mp div)
  obtain ⟨left, right⟩ := trx_spent s sm
  constructor
  · by_contra ne
    apply cap
    rw [pow_succ', ←split]
    exact mul_dvd_mul paid (right ne)
  intro twice
  apply cap
  rw [pow_succ', ←split]
  have step := mul_dvd_mul (dvd_refl s) left
  rw [←mul_assoc, mul_comm s 17] at step
  exact step.trans (mul_dvd_mul twice (dvd_refl _))

/-- A second supported shift outside the mask would exceed a charge. -/
theorem trx_other (vector : chvVector T 53 = tmxL23.1)
    (inside : tlxT.toFinset ⊆ T) (rm : r ∈ T \ tlxT.toFinset)
    (hit : 17 ∣ r+1) (pm : p ∈ T \ tlxT.toFinset) (ne : p ≠ r) :
    ∀ s ∈ crlLabels 53, ¬s ∣ p+1 := by
  intro s sm div
  have both : ({r,p} : Finset ℕ) ⊆ T \ tlxT.toFinset :=
    insert_subset rm (singleton_subset_iff.mpr pm)
  have twice : 17*s ∣ shiftProduct (T \ tlxT.toFinset) := by
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) both)
    rw [prod_insert (by simpa using ne.symm : r ∉ ({p} : Finset ℕ)), prod_singleton]
    exact mul_dvd_mul hit div
  exact (trx_budget vector inside sm ((dvd_mul_left s 17).trans twice)).2 twice

/-- A terminal supplier would have shift 68. That gives 67, a Lotus key. -/
theorem trx_branch (D : Data n S) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = tmxL23.1)
    (inside : tlxT.toFinset ⊆ sourceForest n S 2)
    (rm : r ∈ sourceForest n S 2 \ tlxT.toFinset) (away : r ∉ lotKeys)
    (rem : r % 8 = 3) (hit : 17 ∣ r+1) :
    r ∉ arn_terminals (anchorForest n S) := by
  intro leaf
  have supp := chr_support D (chr_anchor n S) leaf
  rw [shape] at supp
  obtain ⟨j, eq⟩ : 68 ∣ r+1 := by omega
  have ne : j ≠ 1 := by
    intro one
    apply away
    rw [show r = 67 by omega]
    decide +kernel
  obtain ⟨s, pr, dv⟩ := Nat.exists_prime_and_dvd ne
  have odd : s ≠ 2 := by intro two; subst s; omega
  have sd : s ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
  have sm : s ∈ crlLabels 53 :=
    (mem_insert.mp (supp (Nat.mem_primeFactors.mpr ⟨pr,sd,Nat.succ_ne_zero r⟩))).resolve_left odd
  have twice : 17*s ∣ r+1 := by rw [eq]; exact mul_dvd_mul (by decide) dv
  have inc := dvd_prod_of_mem (fun q : ℕ => q+1) rm
  exact (trx_budget vector inside sm (sd.trans inc)).2 (twice.trans inc)

#print axioms trx_spent
#print axioms trx_budget
#print axioms trx_other
#print axioms trx_branch

end FiveSeedForest
