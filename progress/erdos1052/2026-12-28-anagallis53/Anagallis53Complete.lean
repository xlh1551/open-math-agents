import Anagallis53Ordered
import Anagallis53Prefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {k R n f depth : ℕ} {S : Finset ℕ}

/-- A cover may overlap. For every possible pair of numerators, exact
remaining count and ordered path, some successful piece must accept
the early numerator, the later state and every selected minimum. -/
def anxCover (K R f depth : ℕ) : Prop :=
  ∀ (u x h : ℕ) (path : ℕ → ℕ),
    ∃ (early : ℕ → Bool) (gate : ℕ → ℕ → Bool) (allow : ℕ → ℕ → ℕ → ℕ → Bool),
      anxEarly K R f depth early gate allow = true ∧
      early u = true ∧ gate x h = true ∧ ∀ d < f, allow x h d (path d) = true

/-- Soundness of the gated enumeration for a positive reserve k+1.
The bound concerns every ordinary outside prime at least R. -/
theorem anx_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (cut : 58000 ≤ R) (pieces : anxCover (k+1) R f depth) :
    ((kdnOutside n S false).filter fun q => R ≤ q).card ≤ k := by
  by_contra! many
  obtain ⟨u,j,x,y,J,h,lo,hi,state,all⟩ := anx_prefix D large cost at60 depth cut many
  obtain ⟨path, reject⟩ := anx_node (f := f) D large cost at60 state (by decide)
  obtain ⟨early,gate,allow,test,front,enter,permits⟩ := pieces u x h path
  have done := all early (anxReserve (k+1) R f gate allow) front test
  have hit := List.all_eq_true.mp done (h-(k+1)) (List.mem_range.mpr (by omega))
  change (!gate x (k+1+(h-(k+1))) || ajuCut j (k+1+(h-(k+1))) 0 x y ||
    anxNode (k+1) R (allow x (k+1+(h-(k+1)))) f 58000 j (k+1+(h-(k+1))) 0 x y J) =
      true at hit
  rw [Nat.add_sub_of_le lo, enter, Bool.not_true, aju_cut D large cost at60 state.1,
    Bool.false_or, Bool.false_or] at hit
  exact reject (allow x h) permits hit

#print axioms anx_bound

/-- The divisor count is at most seventeen once the depth-thirteen
catalogue gates and five ordered steps have been covered. -/
theorem anx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pieces : anxCover 18 (2^107) 5 13) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 17 := by
  have bound := anx_bound (k := 17) D large cost at60 (by decide : 58000 ≤ 2^107) pieces
  apply (abx_complete D large cost at60).trans
  apply le_trans _ bound
  apply card_le_card
  intro q qm
  obtain ⟨m, big⟩ := mem_filter.mp qm
  exact mem_filter.mpr ⟨(mem_sdiff.mp (ado_root_mem D large cost at60 m).1).1, big.le⟩

#print axioms anx_complete

end FiveSeedForest
