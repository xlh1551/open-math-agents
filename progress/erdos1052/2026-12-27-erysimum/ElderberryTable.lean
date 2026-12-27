import ElderberryBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S : Finset ℕ} {i a b : Bool}

def eldBase (i a b : Bool) : ℚ :=
  if i then 998438/1000000 else if a then 998117/1000000
  else if b then 999206/1000000 else 997093/1000000

def eldForcing (i a b : Bool) : List ℕ :=
  if i then [7,31,37,43,67,127,151,157,163,241,271,373,577,607,631,967]
  else if a then [7,37,43,67,127,151,157,211,271,373,577,607]
  else if b then [7,37,43,67,127,151,157,211,241,271,373,577,607,631,967,1087,1291,2311]
  else [7,31,37,43,67,127,151,157,211,241,271]

theorem eld_floor (mode : eldMode i a b) : eldBase i a b * elcU a ≤ eldLower i a b := by
  have nd : (eldCoreList i a b).Nodup := by
    cases i <;> cases a <;> cases b <;> decide +kernel
  rw [eldLower, eldCore, List.prod_toFinset _ nd]
  cases i <;> cases a <;> cases b <;> simp [eldMode] at mode <;> decide +kernel

theorem eld_test (mode : eldMode i a b) :
    ∀ p ∈ eldForcing i a b, p ∈ eldCore i a b ∧ ctiY false p < eldCredit a p * eldBase i a b := by
  cases i <;> cases a <;> cases b <;> simp [eldMode] at mode <;> decide +kernel

/-- The four combinations force 16, 12, 18 and 11 actual terminals
respectively, counted after removal of the pair when applicable. -/
theorem eld_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels (if i then 41 else 53))
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (hit : p ∈ eldForcing i a b) : p ∈ arn_terminals (clvV n S b) := by
  have mode := eld_mode D large e ha hb
  obtain ⟨pm, test⟩ := eld_test mode p hit
  by_contra miss
  have upper := eld_bound D large e ha hb pm miss
  have lower := mul_le_mul_of_nonneg_left (eld_floor mode) (eld_credit a p).1.le
  rw [←mul_assoc] at lower
  have pos : 0 < elcU a := by unfold elcU; positivity
  exact (mul_lt_mul_of_pos_right test pos).not_ge (lower.trans upper)

#print axioms eld_floor
#print axioms eld_test
#print axioms eld_forced

end FiveSeedForest
