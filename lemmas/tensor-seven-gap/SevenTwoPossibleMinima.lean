import SevenOnePointGap

namespace TensorSevenGrowth
open CriticalTensor

/-- For any seven-slice format, only attainment at the predicted count remains
to distinguish the two possible thresholds. -/
theorem two_possible_minima (m : ℕ) (hm : 7 ≤ m) :
    let r := 7*m*(m+1) ⌈/⌉ (2*m+6)
    (∀ k, Spans 7 m (m+1) k ↔ r ≤ k) ∨
    (∀ k, Spans 7 m (m+1) k ↔ r+1 ≤ k) := by
  let r := 7*m*(m+1) ⌈/⌉ (2*m+6)
  by_cases hit : Spans 7 m (m+1) r
  · exact Or.inl (fun _ => threshold_of_hit hm hit)
  · right
    intro k
    constructor
    · intro hk
      by_contra small
      exact hit (TensorSixGrowth.spans_mono (by omega : k ≤ r) hk)
    · intro enough
      exact TensorSixGrowth.spans_mono enough (all_sizes_plus_one m hm)

#print axioms two_possible_minima
end TensorSevenGrowth
