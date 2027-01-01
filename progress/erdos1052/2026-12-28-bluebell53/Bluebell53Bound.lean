import Bluebell53Ordered

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Every hypothetical catalogue state and ordered path must be
admitted by a successful piece. The path uses indices 3, 2, 1, 0. -/
def blbCover : Prop :=
  ∀ (u x h : ℕ) (path : ℕ → ℕ),
    ∃ (early : ℕ → Bool) (gate : ℕ → ℕ → Bool) (allow : ℕ → ℕ → ℕ → ℕ → Bool),
      blbEarly early gate allow = true ∧
      early u = true ∧ gate x h = true ∧ ∀ d < 4, allow x h d (path d) = true

variable {n : ℕ} {S : Finset ℕ}

/-- No prime counted in either reserve occurs in the small catalogue. -/
theorem blb_retain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (high : 11 ≤ (angHigh n S).card)
    (many : 19 < (angHigh n S ∪ adoRoots n S).card) :
    11 ≤ ((kdnOutside n S false \ adoPrefix n S).filter fun q => 2^107 ≤ q).card ∧
      20 ≤ ((angHigh n S ∪ adoRoots n S) \ adoPrefix n S).card := by
  have miss (q : ℕ) (qm : q ∈ angHigh n S ∪ adoRoots n S) : q ∉ adoPrefix n S := by
    have big := (mem_filter.mp (blb_above D large cost at60 qm)).2
    exact fun early => (mem_filter.mp early).2.not_ge ((by decide : 58000 ≤ 2^27).trans big)
  constructor
  · apply high.trans
    apply card_le_card
    intro q qm
    obtain ⟨out,big⟩ := mem_filter.mp qm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨out,miss q (mem_union.mpr (Or.inl qm))⟩,big⟩
  apply (show 20 ≤ (angHigh n S ∪ adoRoots n S).card from many).trans
  apply card_le_card
  exact fun q qm => mem_sdiff.mpr ⟨qm,miss q qm⟩

#print axioms blb_retain

/-- The uniform lower threshold suffices for the catalogue. In the ordered
part, the high-prime bound and the marked union hold simultaneously. -/
theorem blb_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (high : 11 ≤ (angHigh n S).card) (pieces : blbCover) :
    (angHigh n S ∪ adoRoots n S).card ≤ 19 := by
  by_contra! many
  have count := many.trans_le (card_le_card (blb_above D large cost at60))
  obtain ⟨u,j,x,y,J,h,lo,hi,state,all⟩ :=
    anx_prefix (k := 19) D large cost at60 13 (by decide : 58000 ≤ 2^27) count
  obtain ⟨keep,room⟩ := blb_retain D large cost at60 high many
  have start : blbState 20 n S (adoPrefix n S) 58000 j h 0 x y J :=
    ⟨⟨state.1,keep⟩,room⟩
  obtain ⟨path,reject⟩ := blb_node (f := 4) D large cost at60 start (by decide)
  obtain ⟨early,gate,allow,test,front,enter,permits⟩ := pieces u x h path
  have done := all early (blbReserve gate allow) front test
  change 20 ≤ h at lo
  have hit := List.all_eq_true.mp done (h-20) (List.mem_range.mpr (by omega))
  change (!gate x (20+(h-20)) || ajuCut j (20+(h-20)) 0 x y ||
    blbNode (allow x (20+(h-20))) 4 20 58000 j (20+(h-20)) 0 x y J) = true at hit
  rw [Nat.add_sub_of_le lo, enter, Bool.not_true, aju_cut D large cost at60 state.1,
    Bool.false_or, Bool.false_or] at hit
  exact reject (allow x h) permits hit

#print axioms blb_bound

end FiveSeedForest
