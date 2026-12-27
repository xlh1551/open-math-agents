import FumitoryBinary

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S T E X : Finset ℕ}

theorem fmt_split (sub : X ⊆ fgpKeys) :
    X = (X ∩ fgpFree) ∪ (X ∩ fgpPaid.toFinset) ∧
    Disjoint (X ∩ fgpFree) (X ∩ fgpPaid.toFinset) := by
  constructor
  · ext q
    have hit : q ∈ X → q ∈ fgpPaid.toFinset ∨ q ∈ fgpFree :=
      fun h => mem_union.mp (sub h)
    simp only [mem_union, mem_inter]
    tauto
  exact disjoint_left.mpr fun _ a b =>
    disjoint_left.mp fgp_size.2.2.1 (mem_inter.mp b).2 (mem_inter.mp a).2

theorem fmt_budget (sub : E ⊆ X) (budget : ∀ s : ℕ, charge X s ≤ charge T s) :
    ∀ s ∈ crlLabels 53, charge E s ≤ fmtGet (chvVector T 53) s := by
  intro s sm
  rw [fmt_get T sm]
  apply le_trans _ (budget s)
  rw [ffw_charge, ffw_charge]
  exact sum_le_sum_of_subset sub

/-- A candidate of cost at most 22 yields a valid numerical root, a
free subset and a paid subset satisfying every search constraint. -/
theorem fmt_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22)
    (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11) :
    ∃ G E : Finset ℕ, fmtValid (chvVector (sourceForest n S 2) 53) G E := by
  let T := sourceForest n S 2
  let v := chvVector T 53
  let m := padicValNat 2 n+1-charge T 2
  let M := aubOdd S T
  have prod : chvProduct 53 v = M := by
    unfold v M
    rw [fmt_product, shape]
  have bits : fmtBits v = m := by
    rw [fmtBits, prod]
    exact (chv_index D).symm
  have rate : fmtRatio v = csmRatio m M := by rw [fmtRatio, bits, prod]
  obtain ⟨X, sub, budget, out, bin⟩ := fgp_complete D large shape cost ne bad
  obtain ⟨split, dis⟩ := fmt_split sub
  refine ⟨X ∩ fgpFree, X ∩ fgpPaid.toFinset, inter_subset_right, inter_subset_right, ?_, ?_,
    fmt_budget inter_subset_left budget, fmt_outside sub split dis ?_, fun j => ?_⟩
  · rw [fmt_count, ←shape]
    exact cost
  · rw [bits, prod]
    exact chv_lower D
  · rw [rate, bits]
    exact out
  apply fmt_binary j sub split dis budget
  rw [rate]
  exact bin j

/-- Finite infeasibility is the only remaining hypothesis of the cost bound. -/
theorem fmt_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11)
    (empty : ∀ v G E, ¬fmtValid v G E) :
    23 ≤ oddCost S (sourceForest n S 2) := by
  by_contra! low
  obtain ⟨G, E, ok⟩ := fmt_complete D large shape (by omega) ne bad
  exact empty _ G E ok

#print axioms fmt_split
#print axioms fmt_budget
#print axioms fmt_complete
#print axioms fmt_exclude

end FiveSeedForest
