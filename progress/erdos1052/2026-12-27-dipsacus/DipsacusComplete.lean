import DipsacusBound
import DiphylleiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {b : Bool}

abbrev dpsTest (b : Bool) (v : ChvVector) (V : Finset ℕ) : Prop :=
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  ctoFloor b * ((∏ q ∈ V, ctiY false q) * dpsTail (dpsResidual v V)) ≤ csmRatio m M * (1+1/2^30)

def dpsRows (b : Bool) : List DplRow :=
  (dplRows b).filter fun x => decide (dpsTest b x.1 x.2)

theorem dps_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    (chvVector (sourceForest n S 2) 53, cedPaid n S ∩ ctoFiftyThree.toFinset) ∈ dpsRows b := by
  refine List.mem_filter.mpr ⟨dpl_table D large cost hb, decide_eq_true ?_⟩
  let T := sourceForest n S 2
  let v := chvVector T 53
  let V := cedPaid n S ∩ ctoFiftyThree.toFinset
  have paid : V ⊆ cedPaid n S := inter_subset_left
  obtain ⟨shape, ha⟩ := cyt_cases D large cost hb
  obtain ⟨L, roots, hit⟩ := dia_table D large cost hb
  have empty : ctoFree n S b L ∩ {7,31,127} = ∅ := (dia_check b _ hit).1
  have lower := cypd_y D large ha hb roots empty.symm
  rw [dml_keys D large cost hb] at lower
  simp only [cypZ, prod_empty, mul_one] at lower
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : chvProduct 53 v = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  rw [←shape] at prod
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  change dpsTest b v V
  dsimp only [dpsTest]
  rw [prod, ←index]
  apply le_trans _ lower
  apply mul_le_mul_of_nonneg_left _ (cto_floor_pos b).le
  apply le_trans (mul_le_mul_of_nonneg_left (dps_tail D shape)
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D (paid h)).1.one_lt).le))
  rw [mul_comm, prod_sdiff paid]

theorem dps_count (b : Bool) :
    (dpsRows b).length = (if b then 24 else 7) ∧
    ((dpsRows b).map fun x => (x.1, x.2 ∩ cytFlags b)).toFinset.card = (if b then 11 else 6) ∧
    ((dpsRows b).map Prod.fst).toFinset.card = (if b then 4 else 5) := by
  cases b <;> decide +kernel

theorem dps_limits (b : Bool) : ∀ x ∈ dpsRows b,
    let g := dpsResidual x.1 x.2
    g 11 = 0 ∧ (g 17 = 0 ∨ g 19 = 0) ∧
    (∑ s ∈ crlLabels 53, g s) ≤ (if b then 2 else 1) ∧
    (b = false → 3391 ∈ x.2) := by
  cases b <;> decide +kernel

/-- Every unselected binary shift avoids 11, and all unselected shifts
avoid a common second label, either 17 or 19. -/
theorem dps_exhausted (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    (∀ q ∈ T \ V, ¬11 ∣ q+1) ∧
      ((∀ q ∈ T \ V, ¬17 ∣ q+1) ∨ (∀ q ∈ T \ V, ¬19 ∣ q+1)) := by
  intro T V
  have shape := (cyt_cases D large cost hb).1
  obtain ⟨first, second, _⟩ := dps_limits b _ (dps_table D large cost hb)
  have sub : V ⊆ T := inter_subset_left.trans (dpl_sub n S)
  have avoid (s : ℕ) (sm : s ∈ S) (zero : dpsResidual (chvVector T 53) V s = 0) :
      ∀ q ∈ T \ V, ¬s ∣ q+1 := by
    rw [dps_residual D shape (show V ⊆ ctoFiftyThree.toFinset from inter_subset_right) s sm] at zero
    intro q qm dv
    obtain ⟨inside, miss⟩ := mem_sdiff.mp qm
    have le := dpl_out sub inside miss s
    have pos := ((D.repeated s).mp sm).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
    exact (Nat.not_lt_of_ge (le.trans (le_of_eq zero))) pos
  exact ⟨avoid 11 (by rw [shape]; decide) first,
    second.imp (avoid 17 (by rw [shape]; decide)) (avoid 19 (by rw [shape]; decide))⟩

#print axioms dps_table
#print axioms dps_count
#print axioms dps_limits
#print axioms dps_exhausted

end FiveSeedForest
