import CloverTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a : Bool}

def clvCredit (a : Bool) : ℚ :=
  if a then chrY false 31 * (chrY false 241 * chrY false 967) else 1
def clvLow (a : Bool) : ℚ := (6619/10000) / clvCredit a
def clvHigh (a : Bool) : ℚ := cinU a / cinPair a

theorem clv_credit (a : Bool) :
    0 < clvCredit a ∧ (∏ p ∈ clvSkip a, chrY false p) = clvCredit a := by
  constructor
  · cases a <;> decide +kernel
  cases a <;> simp [clvSkip, clvCredit]

theorem clv_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) : arnRatio (clvV n S a) ≤ clvHigh a := by
  have upper := clv_upper D large ha
  rw [(clv_pair D ha).2, mul_comm] at upper
  exact (le_div_iff₀ (show 0 < cinPair a by cases a <;> norm_num [cinPair])).mpr upper

theorem clv_low (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    clvLow a ≤ ∏ q ∈ arn_terminals (clvV n S a), chrY false q := by
  obtain ⟨sub, dis⟩ := clv_skip D large ha
  have bound := clv_floor D (clv_closed D ha) sub dis
  rw [(clv_credit a).2, mul_comm] at bound
  exact (div_le_iff₀ (clv_credit a).1).mpr bound

/-- The lower bound on the full ordinary ratio incorporates both the
removed pair and the unavailable terminal shifts. -/
theorem clv_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cinPair a * clvLow a ≤ arnRatio (clvU n S) := by
  have one : chrL false = 1 := by norm_num [chrL, chrNum]
  have lower : (∏ q ∈ arn_terminals (clvV n S a), chrY false q) ≤ arnRatio (clvV n S a) := by
    simpa only [chrFactor, one, one_pow, one_mul] using chr_weight false D (clv_closed D ha)
  rw [(clv_pair D ha).2]
  exact mul_le_mul_of_nonneg_left ((clv_low D large ha).trans lower)
    (by cases a <;> norm_num [cinPair])

theorem clv_more (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hit : q ∈ ([127,157] : List ℕ)) :
    q ∈ arn_terminals (clvV n S a) := by
  have test : ∀ p ∈ ([127,157] : List ℕ), chrY false p * clvHigh a < clvLow a :=
    by cases a <;> decide +kernel
  have members : ∀ p ∈ ([127,157] : List ℕ), p ∈ clvList S := by
    unfold clvList citSelect
    split <;> decide +kernel
  have mem : q ∈ clvZ S := List.mem_toFinset.mpr (members q hit)
  have fresh : q ∉ clvSkip a := by
    have h : ∀ p ∈ ([127,157] : List ℕ), p ∉ clvSkip a := by cases a <;> decide
    exact h q hit
  obtain ⟨sub, dis⟩ := clv_skip D large ha
  by_contra miss
  have all : Disjoint (insert q (clvSkip a)) (arn_terminals (clvV n S a)) := by
    apply disjoint_left.mpr
    intro p pm leaf
    rcases mem_insert.mp pm with rfl|sm
    · exact miss leaf
    exact disjoint_left.mp dis sm leaf
  have bound := clv_ratio D (clv_closed D ha) (insert_subset mem sub) all
  rw [prod_insert fresh, (clv_credit a).2, mul_right_comm] at bound
  have lower : clvLow a ≤ chrY false q * arnRatio (clvV n S a) :=
    (div_le_iff₀ (clv_credit a).1).mpr bound
  exact (test q hit).not_ge (lower.trans (mul_le_mul_of_nonneg_left (clv_high D large ha)
    (chr_y_pos false (clv_z_gt S mem)).le))

#print axioms clv_credit
#print axioms clv_high
#print axioms clv_low
#print axioms clv_bound
#print axioms clv_more

end FiveSeedForest
