import Bluebell53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {m n L j h k x y p lo top : ℕ} {S Y : Finset ℕ} {J : List ℕ}

/-- The two endpoint arguments minimize over the same finite set. -/
theorem blb_interval (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : blbState m n S Y L j h k x y J) (ready : ajuReady h x y = true) :
    ∃ p ∈ kdnOutside n S false \ Y, (∀ q ∈ kdnOutside n S false \ Y, p ≤ q) ∧
      orrBot L (ajuU x) (ajuV y) ≤ p ∧ p+1 ≤ blbTop m h x y := by
  obtain ⟨p,pm,least,low,first⟩ :=
    anx_interval D large cost at60 (blb_threshold D large cost at60 state) ready
  obtain ⟨q,qm,other,_,second⟩ := anx_interval D large cost at60 state.1 ready
  have eq : q = p := le_antisymm (other p pm) (least q qm)
  rw [eq] at second
  exact ⟨p,pm,least,low,le_min first second⟩

#print axioms blb_interval

/-- The high primes survive this step. The union loses at most one
member, and any loss below the high threshold passes the root test. -/
theorem blb_next (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (bound : m ≤ ((angHigh n S ∪ adoRoots n S) \ Y).card)
    (small : p < 2^107)
    (keep : 11 ≤ ((kdnOutside n S false \ insert p Y).filter fun q => 2^107 ≤ q).card) :
    blbNext m p ≤ ((angHigh n S ∪ adoRoots n S) \ insert p Y).card := by
  unfold blbNext
  apply max_le
  · apply keep.trans
    apply card_le_card
    intro q qm
    obtain ⟨mem,big⟩ := mem_filter.mp qm
    obtain ⟨out,miss⟩ := mem_sdiff.mp mem
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl (mem_filter.mpr ⟨out,big⟩)),miss⟩
  rw [ord53_erase]
  by_cases old : p ∈ (angHigh n S ∪ adoRoots n S) \ Y
  · have away : p ∉ angHigh n S := fun high => small.not_ge (mem_filter.mp high).2
    have root := (mem_union.mp (mem_sdiff.mp old).1).resolve_left away
    obtain ⟨out,hit⟩ := mem_filter.mp root
    have big := aml_complete D large cost at60 out hit
    have stride := (yrr_root D large (scl_equality D large cost).1
      (((trx_complete D large cost).2 at60).1) out hit).1
    have eligible : 2^27 < p ∧ p%3072 = 1 := ⟨big,by omega⟩
    have count := card_erase_add_one old
    rw [if_pos eligible]
    omega
  rw [erase_eq_of_notMem old]
  split <;> omega

#print axioms blb_next

theorem blb_step (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : blbState m n S Y L j h k x y J) (pm : p ∈ kdnOutside n S false \ Y)
    (least : ∀ q ∈ kdnOutside n S false \ Y, p ≤ q)
    (bottom : lo ≤ p) (upper : p+1 ≤ top) (cap : top < 2^107) :
    orrStep (kdnOutside n S false) Y J.toFinset S lo top (j-h+1) p ∧
      blbState (blbNext m p) n S (insert p Y) (p+1) (j-branchCost p) (h-1)
        (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J) := by
  obtain ⟨step,next⟩ := anx_step D large cost at60 state.1 pm least bottom upper cap
  exact ⟨step,next,blb_next D large cost at60 state.2 (by omega : p < 2^107) next.2⟩

#print axioms blb_step

end FiveSeedForest
