import Ixia41Bounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def ixb41 : ℚ := 1000045/1000000
def ixb79 : ℚ := 1000040/1000000

variable {L : List ℕ} {q s : ℕ} {v : ChvVector} {o t : ℚ} {b : ℚ}

/-- Multiply every joint price by t to the power of its charge at s.
The total adjustment cannot exceed t to the power of the remaining
budget. This permits a stronger suffix test near an exhausted label. -/
theorem ixb_cost (ok : ixbPossible L v o b)
    (sm : s ∈ crlLabels 41) (one : 1 ≤ t) :
    o * b * ixbFloor L (ixbExtra s t) ≤ t^ibsGet v s := by
  obtain ⟨_, keys, op, bp, A, sub, budget, out, bin⟩ := ok
  have tp := zero_lt_one.trans_le one
  have nn (q : ℕ) (qm : q ∈ L.toFinset) : 0 ≤ ixbExtra s t q :=
    mul_nonneg (ixb_joint_pos (keys qm)).le (pow_nonneg tp.le _)
  apply le_trans (mul_le_mul_of_nonneg_left (ixb_floor sub nn) (mul_pos op bp).le)
  unfold ixbExtra
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ←hlp_charge, ←mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg tp.le _) (ixb_joint_bound op out bin)).trans
    (pow_le_pow_right₀ one (budget s sm))

theorem ixb_cost41 (ok : ixbPossible L v o b) :
    o * b * ixbFloor L (ixbExtra 41 ixb41) ≤ ixb41^v.2.2.2.1 := by
  have le := ixb_cost ok (by decide : 41 ∈ crlLabels 41)
    (by norm_num [ixb41] : 1 ≤ ixb41)
  simpa [ibsGet] using le

theorem ixb_cost79 (ok : ixbPossible L v o b) :
    o * b * ixbFloor L (ixbExtra 79 ixb79) ≤ ixb79^v.2.2.2.2 := by
  have le := ixb_cost ok (by decide : 79 ∈ crlLabels 41)
    (by norm_num [ixb79] : 1 ≤ ixb79)
  simpa [ibsGet] using le

def ixbFits (v : ChvVector) (q : ℕ) : Prop :=
  (q+1).factorization 11 ≤ v.1 ∧ (q+1).factorization 17 ≤ v.2.1 ∧
  (q+1).factorization 19 ≤ v.2.2.1 ∧ (q+1).factorization 41 ≤ v.2.2.2.1 ∧
  (q+1).factorization 79 ≤ v.2.2.2.2

def ixbSpend (v : ChvVector) (q : ℕ) : ChvVector :=
  (v.1 - (q+1).factorization 11, v.2.1 - (q+1).factorization 17,
   v.2.2.1 - (q+1).factorization 19, v.2.2.2.1 - (q+1).factorization 41,
   v.2.2.2.2 - (q+1).factorization 79)

theorem ixb_fits (budget : ∀ s ∈ crlLabels 41, (q+1).factorization s ≤ ibsGet v s) :
    ixbFits v q := by
  unfold ixbFits
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [ibsGet] using budget 11 (by decide)
  · simpa [ibsGet] using budget 17 (by decide)
  · simpa [ibsGet] using budget 19 (by decide)
  · simpa [ibsGet] using budget 41 (by decide)
  simpa [ibsGet] using budget 79 (by decide)

theorem ixb_spend (v : ChvVector) (q : ℕ) (sm : s ∈ crlLabels 41) :
    ibsGet (ixbSpend v q) s = ibsGet v s - (q+1).factorization s := by
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl|rfl|rfl|rfl|rfl <;> simp [ibsGet, ixbSpend]

#print axioms ixb_cost
#print axioms ixb_cost41
#print axioms ixb_cost79
#print axioms ixb_fits
#print axioms ixb_spend

end FiveSeedForest
