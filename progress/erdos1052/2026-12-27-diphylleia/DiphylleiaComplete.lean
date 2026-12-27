import DiphylleiaCheck
import DiphylleiaTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem dpl_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    (chvVector (sourceForest n S 2) 53, cedPaid n S ∩ ctoFiftyThree.toFinset) ∈ dplRows b := by
  obtain ⟨L, _, hit⟩ := dml_table D large cost hb
  rw [dml_keys D large cost hb] at hit
  have none := dpl_check b _ hit
  by_contra miss
  have sub : cedPaid n S ∩ cytFlags b ⊆ cedPaid n S ∩ ctoFiftyThree.toFinset :=
    inter_subset_inter (Subset.refl _) (dml_flags b)
  have found := dpl_walk (dpl_tests D large cost hb) miss (dplLater b) sub (by
    intro p pm
    obtain ⟨paid, small⟩ := mem_inter.mp pm
    by_cases h : p ∈ cytFlags b
    · exact Or.inl (mem_inter.mpr ⟨paid, h⟩)
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_toFinset.mp small, decide_eq_true h⟩))
  exact Bool.false_ne_true (none.symm.trans found)

theorem dpl_exhausted (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    charge V 11 = charge T 11 := by
  intro T V
  have shape := (cyt_cases D large cost hb).1
  have sm : 11 ∈ S := by rw [shape]; decide
  have h := (dpl_limits b _ (dpl_table D large cost hb)).2.1
  change charge T 11 - cypDebit false V 11 = 0 at h
  rw [dml_exact D shape (show V ⊆ ctoFiftyThree.toFinset from inter_subset_right) sm] at h
  exact Nat.le_antisymm (dml_mono (inter_subset_left.trans (dpl_sub n S)) _) (Nat.sub_eq_zero_iff_le.mp h)

#print axioms dpl_table
#print axioms dpl_exhausted

end FiveSeedForest
