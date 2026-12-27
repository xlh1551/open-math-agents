import Iberis41Binary

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S T E X : Finset ℕ}

theorem ibs_split (sub : X ⊆ hyrKeys) :
    X = (X ∩ hyrFree) ∪ (X ∩ hyrPaid.toFinset) ∧
    Disjoint (X ∩ hyrFree) (X ∩ hyrPaid.toFinset) := by
  constructor
  · ext q
    have hit : q ∈ X → q ∈ hyrPaid.toFinset ∨ q ∈ hyrFree :=
      fun h => mem_union.mp (sub h)
    simp only [mem_union, mem_inter]
    tauto
  exact disjoint_left.mpr fun _ a b =>
    disjoint_left.mp hyr_size.2.2.1 (mem_inter.mp b).2 (mem_inter.mp a).2

theorem ibs_budget (sub : E ⊆ X) (budget : ∀ s : ℕ, charge X s ≤ charge T s) :
    ∀ s ∈ crlLabels 41, charge E s ≤ ibsGet (chvVector T 41) s := by
  intro s sm
  rw [ibs_get T sm]
  apply le_trans _ (budget s)
  rw [hlp_charge, hlp_charge]
  exact sum_le_sum_of_subset sub

/-- A candidate of cost at most 13 yields a valid numerical root, a
free subset and a paid subset satisfying every search constraint. -/
theorem ibs_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    ∃ G E : Finset ℕ, ibsValid (chvVector (sourceForest n S 2) 41) G E := by
  let T := sourceForest n S 2
  let v := chvVector T 41
  let m := padicValNat 2 n+1-charge T 2
  let M := aubOdd S T
  have prod : chvProduct 41 v = M := by
    unfold v M
    rw [ibs_product, shape]
  have bits : ibsBits v = m := by
    rw [ibsBits, prod]
    exact (chv_index D).symm
  have rate : ibsRatio v = csmRatio m M := by rw [ibsRatio, bits, prod]
  obtain ⟨X, sub, budget, out, bin⟩ := hyr_complete D large shape cost
  obtain ⟨split, dis⟩ := ibs_split sub
  refine ⟨X ∩ hyrFree, X ∩ hyrPaid.toFinset, inter_subset_right, inter_subset_right, ?_, ?_,
    ibs_budget inter_subset_left budget, ibs_outside sub split dis ?_, ?_⟩
  · rw [ibs_count, ←shape]
    exact cost
  · rw [bits, prod]
    exact chv_lower D
  · rw [rate, bits]
    exact out
  apply ibs_binary sub split dis budget
  rw [rate]
  exact bin

/-- Finite infeasibility is the only remaining hypothesis of the cost bound. -/
theorem ibs_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41)
    (empty : ∀ v G E, ¬ibsValid v G E) :
    14 ≤ oddCost S (sourceForest n S 2) := by
  by_contra! low
  obtain ⟨G, E, ok⟩ := ibs_complete D large shape (by omega)
  exact empty _ G E ok

#print axioms ibs_split
#print axioms ibs_budget
#print axioms ibs_complete
#print axioms ibs_exclude

end FiveSeedForest
