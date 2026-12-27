import DroseraTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

def drsLow : List DplRow := [
  ((0,3,3,3,2), {67,151,157,607,631,1087,1801,3391,4027}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,10111}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,10111,13567}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,16747}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3001,3391,13567}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3391,4027,10111}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3391,4027,12007}),
  ((0,3,3,3,2), {67,157,211,607,631,1087,3391,4027,5167}),
  ((1,4,3,1,2), {37,43,67,151,157,607,631,1087,2311,3391}),
  ((1,4,3,1,2), {37,43,67,151,157,607,631,1087,2311,13567})]

def drsHigh : List DplRow := [
  ((0,5,3,2,1), {37,67,151,157,211,271,1087,2311,3391}),
  ((1,4,3,1,2), {43,151,157,271,607,631,2311,3391,5167})]

def drsRows (b : Bool) : List DplRow := if b then drsLow else drsHigh

theorem drs_check_rows (b : Bool) : ∀ x ∈ dpsRows b, drsTests b x.1 x.2 → x ∈ drsRows b := by
  cases b <;> decide +kernel

theorem drs_count (b : Bool) :
    (drsRows b).length = (if b then 10 else 2) ∧
    ((drsRows b).map fun x => (x.1, x.2 ∩ cytFlags b)).toFinset.card = (if b then 6 else 2) ∧
    ((drsRows b).map Prod.fst).toFinset.card = 2 := by
  cases b <;> decide +kernel

theorem drs_limits (b : Bool) : ∀ x ∈ drsRows b,
    let g := dpsResidual x.1 x.2
    (∑ s ∈ crlLabels 53, g s) ≤ 1 ∧ g 11 = 0 ∧ g 17 = 0 ∧ g 79 = 0 ∧
    (b = true → 67 ∈ x.2 ∧ 631 ∈ x.2 ∧ 1087 ∈ x.2) ∧
    (b = false → 151 ∈ x.2 ∧ 157 ∈ x.2 ∧ 271 ∈ x.2 ∧ 2311 ∈ x.2 ∧ 3391 ∈ x.2) ∧
    (3391 ∈ x.2 ∨ 13567 ∈ x.2) := by
  cases b <;> decide +kernel

/-- The assignments list the exact small paid binary terminals. Membership
is necessary and does not assert existence of a corresponding forest. -/
theorem drs_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    (chvVector (sourceForest n S 2) 53, cedPaid n S ∩ ctoFiftyThree.toFinset) ∈ drsRows b :=
  drs_check_rows b _ (dps_table D large cost hb) (drs_tests D large cost hb)

theorem drs_remainder (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let R := T \ V
    oddCost S R ≤ 1 ∧ charge R 11 = 0 ∧ charge R 17 = 0 ∧ charge R 79 = 0 := by
  intro T V R
  let g := dpsResidual (chvVector T 53) V
  have shape := (cyt_cases D large cost hb).1
  have sub : V ⊆ T := inter_subset_left.trans (dpl_sub n S)
  have correct (s : ℕ) (sm : s ∈ S) : charge R s = g s := by
    have add : charge R s + charge V s = charge T s := by
      rw [dml_sum, dml_sum, dml_sum]
      exact sum_sdiff sub
    have eq := dps_residual D shape (show V ⊆ ctoFiftyThree.toFinset from inter_subset_right) s sm
    change g s = charge T s - charge V s at eq
    rw [eq, ←add, Nat.add_sub_cancel]
  obtain ⟨cap, a, c, e, _⟩ := drs_limits b _ (drs_table D large cost hb)
  refine ⟨?_, (correct 11 (by rw [shape]; decide)).trans a,
    (correct 17 (by rw [shape]; decide)).trans c,
    (correct 79 (by rw [shape]; decide)).trans e⟩
  unfold oddCost
  rw [sum_congr rfl correct, shape]
  exact cap

#print axioms drs_check_rows
#print axioms drs_count
#print axioms drs_limits
#print axioms drs_table
#print axioms drs_remainder

end FiveSeedForest
