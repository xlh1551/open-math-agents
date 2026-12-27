import GazaniaBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def gzn53 : ℚ := 1000045/1000000
def gzn79 : ℚ := 1000040/1000000

variable {L : List ℕ} {q s : ℕ} {v : ChvVector} {o t : ℚ} {b : EybMode → ℚ}

/-- Multiply every joint price by t to the power of its charge at s.
The total adjustment cannot exceed t to the power of the remaining
budget. This permits a stronger suffix test near an exhausted label. -/
theorem gzn_cost (ok : gznPossible L v o b) (j : EybMode)
    (sm : s ∈ crlLabels 53) (one : 1 ≤ t) :
    o * b j * gznFloor L (gznExtra j s t) ≤ t^fmtGet v s := by
  obtain ⟨_, keys, op, bp, A, sub, budget, out, bin⟩ := ok
  have tp := zero_lt_one.trans_le one
  have nn (q : ℕ) (qm : q ∈ L.toFinset) : 0 ≤ gznExtra j s t q :=
    mul_nonneg (gzn_joint_pos j (keys qm)).le (pow_nonneg tp.le _)
  apply le_trans (mul_le_mul_of_nonneg_left (gzn_floor sub nn) (mul_pos op (bp j)).le)
  unfold gznExtra
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ←ffw_charge, ←mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg tp.le _) (gzn_joint_bound op out j (bin j))).trans
    (pow_le_pow_right₀ one (budget s sm))

theorem gzn_cost53 (ok : gznPossible L v o b) :
    o * b .primary * gznFloor L (gznExtra .primary 53 gzn53) ≤ gzn53^v.2.2.2.1 := by
  have le := gzn_cost ok .primary (by decide : 53 ∈ crlLabels 53)
    (by norm_num [gzn53] : 1 ≤ gzn53)
  simpa [fmtGet] using le

theorem gzn_cost79 (ok : gznPossible L v o b) :
    o * b .primary * gznFloor L (gznExtra .primary 79 gzn79) ≤ gzn79^v.2.2.2.2 := by
  have le := gzn_cost ok .primary (by decide : 79 ∈ crlLabels 53)
    (by norm_num [gzn79] : 1 ≤ gzn79)
  simpa [fmtGet] using le

def gznFits (v : ChvVector) (q : ℕ) : Prop :=
  (q+1).factorization 11 ≤ v.1 ∧ (q+1).factorization 17 ≤ v.2.1 ∧
  (q+1).factorization 19 ≤ v.2.2.1 ∧ (q+1).factorization 53 ≤ v.2.2.2.1 ∧
  (q+1).factorization 79 ≤ v.2.2.2.2

def gznSpend (v : ChvVector) (q : ℕ) : ChvVector :=
  (v.1 - (q+1).factorization 11, v.2.1 - (q+1).factorization 17,
   v.2.2.1 - (q+1).factorization 19, v.2.2.2.1 - (q+1).factorization 53,
   v.2.2.2.2 - (q+1).factorization 79)

theorem gzn_fits (budget : ∀ s ∈ crlLabels 53, (q+1).factorization s ≤ fmtGet v s) :
    gznFits v q := by
  unfold gznFits
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [fmtGet] using budget 11 (by decide)
  · simpa [fmtGet] using budget 17 (by decide)
  · simpa [fmtGet] using budget 19 (by decide)
  · simpa [fmtGet] using budget 53 (by decide)
  simpa [fmtGet] using budget 79 (by decide)

theorem gzn_spend (v : ChvVector) (q : ℕ) (sm : s ∈ crlLabels 53) :
    fmtGet (gznSpend v q) s = fmtGet v s - (q+1).factorization s := by
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl|rfl|rfl|rfl|rfl <;> simp [fmtGet, gznSpend]

#print axioms gzn_cost
#print axioms gzn_cost53
#print axioms gzn_cost79
#print axioms gzn_fits
#print axioms gzn_spend

end FiveSeedForest
