import DiphylleiaTail
import DiphylleiaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

/-- Both inequalities use the same complete set of small binary paid
terminals. Only the remaining shifts are priced at the uniform bound. -/
theorem dpl_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    dplTests b (chvVector (sourceForest n S 2) 53) (cedPaid n S ∩ ctoFiftyThree.toFinset) := by
  let T := sourceForest n S 2
  let v := chvVector T 53
  let V := cedPaid n S ∩ ctoFiftyThree.toFinset
  have small : V ⊆ ctoFiftyThree.toFinset := inter_subset_right
  have paid : V ⊆ cedPaid n S := inter_subset_left
  have keys : V ⊆ cypKeys n S b := by rw [dml_keys D large cost hb]; exact paid
  obtain ⟨shape, ha⟩ := cyt_cases D large cost hb
  obtain ⟨L, roots, hit⟩ := dia_table D large cost hb
  have empty : ctoFree n S b L ∩ {7,31,127} = ∅ := (dia_check b _ hit).1
  have upper := dgt_r D large ha hb rfl shape roots empty.symm keys
  have lower := cypd_y D large ha hb roots empty.symm
  rw [dml_keys D large cost hb] at lower
  simp only [cypF, cypZ, prod_empty, mul_one] at upper lower
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : chvProduct 53 v = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  have residual : (∑ s ∈ S, (crwH 53 v s - cypDebit false V s)) =
      ∑ s ∈ S, (charge T s - charge V s) := by
    apply sum_congr rfl
    intro s sm
    rw [correct s sm, dml_exact D shape small sm]
  dsimp only [dplTests, dplFits]
  rw [prod, ←index, ←shape]
  refine ⟨?_, upper, ?_⟩
  · intro s sm
    rw [correct s sm, dml_exact D shape small sm]
    exact dml_mono (paid.trans (dpl_sub n S)) s
  rw [residual]
  exact (mul_le_mul_of_nonneg_left (dpl_tail D shape) (cto_floor_pos b).le).trans lower

#print axioms dpl_tests

end FiveSeedForest
