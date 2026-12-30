import Woodruff53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

def wmwKeys : Finset ℕ := clvForced ∪ tlxU.toFinset

def wmwPool : List ℕ := [17,43,53,61,67,73,103,127,157,211,271,607,1087,2311,3391,8191]

theorem wmw_keys :
    wmwKeys.card = 18 ∧ tulKeys false ⊆ wmwKeys ∧
    valBudget false ⊆ wmwPool.toFinset ∧
    ∀ p ∈ wmwKeys, 5 ≤ p ∧ p ∉ crlLabels 53 ∧
      (p ∉ wmwPool.toFinset → ∃ q ∈ wmwKeys, p ∣ q+1) := by
  decide +kernel

theorem wmw_inside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    wmwKeys ⊆ anchorForest n S := by
  intro p pm
  have low := (wmw_keys.2.2.2 p pm).1
  have key : p ∈ tgnFixed := mem_insert_of_mem (mem_insert_of_mem pm)
  exact mem_erase.mpr ⟨by omega, (mem_insert.mp
    (tgn_fixed D large cost at60 key)).resolve_left (by omega)⟩

/-- Count the remaining vertices separately from the twenty fixed primes. -/
theorem wmw_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (anchorForest n S \ wmwKeys).card + 20 ≤ (insert 2 (sourceForest n S 2)).card := by
  have dis : Disjoint (anchorForest n S \ wmwKeys) tgnFixed := by
    apply disjoint_left.mpr
    intro p pm inside
    obtain ⟨h, miss⟩ := mem_sdiff.mp pm
    have ne := (mem_erase.mp h).1
    have two := (mem_filter.mp (mem_of_mem_erase ((chr_anchor n S).1 h))).2.1
    exact miss ((mem_insert.mp ((mem_insert.mp inside).resolve_left two)).resolve_left ne)
  have sub : anchorForest n S \ wmwKeys ⊆ insert 2 (sourceForest n S 2) :=
    fun _ m => mem_insert_of_mem (mem_of_mem_erase (mem_sdiff.mp m).1)
  have h := card_le_card (union_subset sub (tgn_fixed D large cost at60))
  rwa [card_union_of_disjoint dis, tgn_size.1] at h

#print axioms wmw_keys
#print axioms wmw_inside
#print axioms wmw_count

end FiveSeedForest
