import ArctotisTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V Y : Finset ℕ}

-- The local count of SpringPoint can retain the full number of
-- ordinary children at every vertex with a positive charge.
theorem arc_point (D : Data n S) (qm : q∈anchorForest n S)
    (paid : ∀ q∈Y,0<oddCost S {q}) :
    let W := anchorForest n S
    let c := (ordinaryChildren W q).card
    1+(if q∈Y then c else 0) ≤ c+oddCost S {q}+(if q∈hueMersenne W then 1 else 0) := by
  intro W c
  by_cases m : q∈Y
  · rw [if_pos m]
    have := paid q m
    omega
  rw [if_neg m]
  by_cases zero : oddCost S {q}=0
  · by_cases empty : c=0
    · have leaf : q∈hueMersenne W := arc_terminal D qm empty zero
      rw [if_pos leaf]
      omega
    omega
  omega

theorem arc_selected (sub : Y⊆V) (f : ℕ→ℕ) :
    (∑ q∈V,if q∈Y then f q else 0)=∑ q∈Y,f q := by
  have fit : V.filter (fun q => q∈Y)=Y := by
    ext q
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [←sum_filter,fit]

-- The disjoint-child sum is the same as in SpringSums. The selected
-- vertices need not have disjoint descendant trees.
theorem arc_budget (D : Data n S) (inc : Y⊆anchorForest n S)
    (paid : ∀ q∈Y,0<oddCost S {q}) :
    let W := anchorForest n S
    (basinRoots W).card+(∑ q∈Y,(ordinaryChildren W q).card)≤
      oddCost S (sourceForest n S 2)+(hueMersenne W).card := by
  intro W
  have point : (∑ q∈W,(1+(if q∈Y then (ordinaryChildren W q).card else 0))) ≤
      ∑ q∈W,((ordinaryChildren W q).card+oddCost S {q}+
        (if q∈hueMersenne W then 1 else 0)) :=
    sum_le_sum fun _ m => arc_point D m paid
  have cost : (∑ q∈W,oddCost S {q})≤oddCost S (sourceForest n S 2) := by
    rw [cost_by_vertex S (sourceForest n S 2)]
    exact sum_le_sum_of_subset (erase_subset _ _)
  have mers : hueMersenne W⊆W := filter_subset _ _
  have sel : (∑ q∈W,if q∈Y then (ordinaryChildren W q).card else 0)=
      ∑ q∈Y,(ordinaryChildren W q).card := arc_selected inc (fun q => (ordinaryChildren W q).card)
  have count : (∑ q∈W,if q∈hueMersenne W then 1 else 0)=(hueMersenne W).card := by
    rw [arc_selected mers (fun _ => 1),card_eq_sum_ones]
  have sub : W⊆ordinary n S := arc_ordinary n S
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at point
  rw [sel,count,←card_biUnion (ordinary_children_disjoint D sub)] at point
  have eq := card_sdiff_add_card_eq_card (basin_inside W)
  unfold basinRoots
  omega

#print axioms arc_point
#print axioms arc_selected
#print axioms arc_budget

end FiveSeedForest
