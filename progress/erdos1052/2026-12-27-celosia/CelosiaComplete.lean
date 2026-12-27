import CelosiaTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ}

def cedFloor (O : Finset ℕ) : ℚ :=
  (if 7 ∈ O then 1 else 51/64) *
    ((if 31 ∈ O then 1 else 243/256) * (507/512 * (3071/3072)))

theorem ced_values :
    cedY 7 = 51/64 ∧ cedY 31 = 243/256 ∧ cedY 127 = 507/512 := by
  norm_num [cedY, cedC, show cedScale 7 = 5 by decide, show cedScale 31 = 5 by decide,
    show cedScale 127 = 2 by decide]

theorem ced_miss (h : q ∈ cedFree n S) : q ∉ crdOutside n S := by
  have hit : q ∈ anchorForest n S := (mem_filter.mp (mem_filter.mp h).1).1
  exact fun out => (mem_sdiff.mp out).2 (mem_insert_of_mem (mem_of_mem_erase hit))

theorem ced_floor_pos (O : Finset ℕ) : 0 < cedFloor O := by
  unfold cedFloor
  split_ifs <;> norm_num

theorem ced_free (D : Data n S) :
    cedFloor (crdOutside n S) ≤ ∏ q ∈ cedFree n S, cedY q := by
  let L := cedFree n S
  have sub7 : L.erase 7 ⊆ L := erase_subset _ _
  have sub31 : (L.erase 7).erase 31 ⊆ L := (erase_subset _ _).trans sub7
  have sub127 : ((L.erase 7).erase 31).erase 127 ⊆ L := (erase_subset _ _).trans sub31
  unfold cedFloor
  refine ced_remove D (L:=L) (q:=7) Subset.rfl ?_ ?_ ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h
    rw [if_neg (ced_miss h), ced_values.1]
  refine ced_remove D (q:=31) sub7 ?_ ?_ ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h
    rw [if_neg (ced_miss (sub7 h)), ced_values.2.1]
  refine ced_remove D (q:=127) sub31 (by norm_num) (by norm_num)
    (fun _ => ced_values.2.2.ge) ?_
  exact ced_tail D sub127 (by simp) (by simp) (by simp)

-- The paid product is left explicit for price bounds at any odd cost.
theorem ced_complete (D : Data n S) :
    cedFloor (crdOutside n S) * (∏ q ∈ cedPaid n S, cedY q) ≤
      arnRatio (anchorForest n S) := by
  have nn : 0 ≤ ∏ q ∈ cedPaid n S, cedY q := by
    apply prod_nonneg
    intro q h
    have m : q ∈ anchorForest n S := (mem_filter.mp (mem_filter.mp h).1).1
    exact ced_nonneg (ced_spec D (ced_anchor n S m)).1.one_lt
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (ced_free D) nn).trans (ced_split D)

#print axioms ced_values
#print axioms ced_miss
#print axioms ced_floor_pos
#print axioms ced_free
#print axioms ced_complete

end FiveSeedForest
