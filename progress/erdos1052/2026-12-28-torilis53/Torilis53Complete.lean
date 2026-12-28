import Torilis53Forest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem trx_gap :
    trxRate * (fmtRatio tmxL23.1 * (1+1/2^30)) <
      lotTail * (∏ q ∈ tlxT.toFinset, llbY q) := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

/-- The low branch is impossible at index sixty. -/
theorem trx_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    n.factorization 11 ≠ 2 := by
  intro eq
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxL23.1 :=
    (tlx_select (b := true) D large cost at60 (by simp [eq])).1
  have exactKeys := (tlx_complete D large cost at60).2.1 eq
  have upper : arnRatio (anchorForest n S) ≤ fmtRatio tmxL23.1 * (1+1/2^30) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).2
  exact trx_gap.not_ge ((trx_binary D large shape vector exactKeys).trans
    (mul_le_mul_of_nonneg_left upper (zero_le_one.trans trx_rate)))

/-- Low now starts at 61. At 60 the high vector and all fourteen
keys are fixed, with 13567 the only possible additional key. -/
theorem trx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    (n.factorization 11 = 2 → 61 ≤ kdnM n S) ∧
    (kdnM n S = 60 → 4 ∣ n.factorization 11 ∧
      chvVector (sourceForest n S 2) 53 = (1,6,2,3,1) ∧
      (lotChosen n S = tlxU.toFinset ∨ lotChosen n S = insert 13567 tlxU.toFinset)) := by
  constructor
  · intro eq
    have lower := thl_complete D large cost
    have ne : kdnM n S ≠ 60 := fun at60 => trx_high D large cost at60 eq
    omega
  intro at60
  have ne := trx_high D large cost at60
  exact ⟨(scl_equality D large cost).2.resolve_left ne,
    (tmx_complete D large cost at60).2.1 ne, (tlx_complete D large cost at60).2.2 ne⟩

#print axioms trx_gap
#print axioms trx_high
#print axioms trx_complete

end FiveSeedForest
