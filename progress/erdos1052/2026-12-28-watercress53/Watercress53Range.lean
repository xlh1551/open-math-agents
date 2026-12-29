import Watercress53Upper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m a b start : ℕ} {S W : Finset ℕ} {pool : List ℕ}

/-- The next vertex lies in this integer interval. The pool may
contain repeated entries, so its length bounds the cardinality. -/
theorem wcr_range (D : Data n S) (ready : vltReady n S W pool.toFinset)
    (mm : m ∈ W) (least : ∀ q ∈ W, m ≤ q) (floor : start ≤ m)
    (bp : 0 < b) (gap : (wcrScale+1)*b < a*wcrScale)
    (low : 1/vsaDelta ≤ (a:ℚ)/b * arnRatio W)
    (high : (a:ℚ)/b * arnRatio W ≤ vsaDelta) :
    max start (wcrLo wcrScale a b) ≤ m ∧ m ≤ wcrHi wcrScale a b pool.length := by
  have mp := (ced_spec D (ready.1 mm)).1.one_lt.le
  obtain ⟨lo, hi⟩ := vnc_complete D (ready.1.trans (erase_subset _ _)) ready.2.2 mm
    least (by positivity) low high
  rw [wcr_scale.2] at lo hi
  exact ⟨max_le floor (wcr_lower wcr_scale.1 bp gap lo),
    wcr_upper wcr_scale.1 bp gap mp pool.toFinset_card_le hi⟩

theorem wcr_update (a b m : ℕ) (W : Finset ℕ)
    (price : (m:ℚ)/(m+1) * arnRatio (W.erase m) = arnRatio W) :
    ((↑(a*m:ℕ)):ℚ) / ↑(b*(m+1):ℕ) * arnRatio (W.erase m) =
      (a:ℚ)/b * arnRatio W := by
  rw [←price, ←mul_assoc, div_mul_div_comm]
  push_cast
  rfl

#print axioms wcr_range
#print axioms wcr_update

end FiveSeedForest
