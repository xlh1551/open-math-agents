import TensorAnchorCount

namespace TensorFixedSlice

theorem next_isAnchor (a m : ℕ) (hm : a+3≤m) :
    isAnchor a (m+2) = decide (0<saving a m) := by
  have h₁ : m+2≠a+3 := by omega
  have h₂ : m+2≠a+4 := by omega
  have h₃ : a+5≤m+2 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [isAnchor,decide_eq_true_eq,h₁,h₂,h₃,false_or,true_and,Nat.add_sub_cancel,saving_pos_iff]

theorem strictSteps_as_anchors (a m t : ℕ) (hm : a+3≤m) :
    strictSteps a m t = ((List.range t).filter (fun j => isAnchor a (m+2*j+2))).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [strictSteps,ih,List.range_succ,List.filter_append,List.length_append]
    by_cases hit : 0<saving a (m+2*t) <;>
      simp [next_isAnchor a (m+2*t) (by omega), hit]

/-- The two first cases, plus the exceptional steps on each parity. Here n=a+3. -/
def totalAnchors (a : ℕ) : ℕ := 2+finalCount a (a+3)+finalCount a (a+4)

theorem totalAnchors_stable (a : ℕ) :
    ∃ T, ∀ t≥T, 2+strictSteps a (a+3) t+strictSteps a (a+4) t = totalAnchors a := by
  obtain ⟨p,hp⟩ := finalCount_stable a (a+3) (by omega)
  obtain ⟨q,hq⟩ := finalCount_stable a (a+4) (by omega)
  refine ⟨max p q,?_⟩
  intro t ht
  rw [hp t ((le_max_left p q).trans ht), hq t ((le_max_right p q).trans ht)]
  rfl

/-- Count the two initial sizes and all later members of the project's anchor
predicate, along both parities. Every candidate size appears exactly once. -/
theorem anchorLists_stable (a : ℕ) : ∃ T, ∀ t≥T,
    2+((List.range t).filter (fun j => isAnchor a ((a+3)+2*j+2))).length
     +((List.range t).filter (fun j => isAnchor a ((a+4)+2*j+2))).length
      =totalAnchors a := by
  simpa only [←strictSteps_as_anchors a (a+3) _ le_rfl,
    ←strictSteps_as_anchors a (a+4) _ (by omega)] using totalAnchors_stable a

theorem example_counts :
    totalAnchors 4=5 ∧ totalAnchors 5=7 ∧ totalAnchors 6=10 ∧
    totalAnchors 14=38 ∧ totalAnchors 97=831 ∧ totalAnchors 997=30061 := by
  decide +kernel

#print axioms anchorLists_stable
#print axioms totalAnchors_stable
#print axioms example_counts
end TensorFixedSlice
