import Bellflower53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- The same minimum must meet both upper bounds. At least m remaining
primes reach the lower threshold and at least eleven reach the higher one. -/
def blbTop (m h x y : ℕ) : ℕ :=
  min (anxTop m (2^27) h x y) (anxTop 11 (2^107) h x y)

/-- Below the higher threshold, a member of the union has to be a root.
A false positive can only weaken the lower bound. -/
def blbNext (m p : ℕ) : ℕ :=
  max 11 (if 2^27 < p ∧ p%3072 = 1 then m-1 else m)

/-- The bound m on the remaining union is separate from the root counter
k used by aliChild. An unfinished or unbounded search returns false. -/
def blbNode (allow : ℕ → ℕ → Bool) : ℕ → ℕ → AjuSearch
  | 0 => fun _ _ _ _ _ _ _ _ => false
  | f+1 => fun m L j h k x y J =>
    let lo := orrBot L (ajuU x) (ajuV y)
    let top := blbTop m h x y
    ajuReady h x y && (decide (top ≤ lo) ||
      (decide (top < 2^107) &&
        oxsVisit (fun i t =>
          let next := blbNext m (t-1)
          decide (h-1 < next) || !allow f (t-1) ||
            aliChild (blbNode allow f next) j h k x y J i t) J lo top (j-h+1)))

def blbReserve (gate : ℕ → ℕ → Bool)
    (permit : ℕ → ℕ → ℕ → ℕ → Bool) : NglFinish := fun j x y J =>
  (List.range (j+1-20)).all fun a =>
    let h := 20+a
    Bool.not (gate x h) || ajuCut j h 0 x y ||
      blbNode (permit x h) 4 20 58000 j h 0 x y J

def blbEarly (front : ℕ → Bool) (gate : ℕ → ℕ → Bool)
    (permit : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  anxFront 20 (2^27) front (blbReserve gate permit) 13 zzpRows
    (nmxBuild 58000 zzpRows) (38-20) (tgnP trfBase) (tgnQ trfBase) trfKeys

/-- Both reserves refer to primes outside the same processed set Y.
Primes belonging to both classes count just once toward m. -/
def blbState (m n : ℕ) (S Y : Finset ℕ) (L j h k x y : ℕ) (J : List ℕ) : Prop :=
  anxState 11 (2^107) n S Y L j h k x y J ∧
    m ≤ ((angHigh n S ∪ adoRoots n S) \ Y).card

variable {m n L j h k x y : ℕ} {S Y : Finset ℕ} {J : List ℕ}

theorem blb_above (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    angHigh n S ∪ adoRoots n S ⊆ (kdnOutside n S false).filter fun q => 2^27 ≤ q := by
  intro q qm
  rcases mem_union.mp qm with high|root
  · obtain ⟨out,big⟩ := mem_filter.mp high
    exact mem_filter.mpr ⟨out,(by decide : (2:ℕ)^27 ≤ 2^107).trans big⟩
  obtain ⟨mem,hit⟩ := mem_filter.mp root
  exact mem_filter.mpr ⟨(mem_sdiff.mp (ado_root_mem D large cost at60 root).1).1,
    (aml_complete D large cost at60 mem hit).le⟩

#print axioms blb_above

theorem blb_threshold (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : blbState m n S Y L j h k x y J) :
    anxState m (2^27) n S Y L j h k x y J := by
  refine ⟨state.1.1,state.2.trans (card_le_card ?_)⟩
  intro q qm
  obtain ⟨mem,miss⟩ := mem_sdiff.mp qm
  obtain ⟨out,big⟩ := mem_filter.mp (blb_above D large cost at60 mem)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨out,miss⟩,big⟩

#print axioms blb_threshold

theorem blb_enough (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : blbState m n S Y L j h k x y J) : m ≤ h :=
  (blb_threshold D large cost at60 state).2.trans
    ((card_le_card (filter_subset _ _)).trans state.1.1.1.le)

#print axioms blb_enough

end FiveSeedForest
