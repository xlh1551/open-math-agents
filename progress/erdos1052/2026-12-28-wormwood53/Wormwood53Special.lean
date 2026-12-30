import Wormwood53Room

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S W : Finset ℕ}

/-- A shift using both spare labels must be the exceptional root's shift. -/
def wmwSpecial (W : Finset ℕ) : Prop := ∀ q ∈ W, 901 ∣ q+1 → q % 8 = 3

theorem wmw_special (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    wmwSpecial (anchorForest n S \ wmwKeys) := by
  obtain ⟨_, r, _, z, rm, _, _, res, label, dv, _⟩ := wdr_complete D large cost at60
  obtain ⟨pr, inside, _⟩ := wdr_root D large cost at60 rm
  have hit := (Nat.mem_primeFactors.mp rm).2.1.trans (arn_factor (arn_start D).odd)
  have key : r ∉ wmwKeys := by
    intro selected
    have part : r ∈ tgnFixed := mem_insert_of_mem (mem_insert_of_mem selected)
    exact tul_not_root D (tul_seven D large cost at60) (mem_insert_of_mem part)
      pr (wmw_keys.2.2.2 r selected).1 hit
  have member : r ∈ anchorForest n S \ wmwKeys :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp inside).1, key⟩
  have good : z.Prime ∧ z ≠ 2 ∧ z ∣ 901 := by
    rcases label with rfl | ⟨rfl, _⟩ <;> decide
  have unique := ((wmw_room D large cost at60).2.2 r member z good.1 good.2.1 dv).2.2
  intro q qm both
  rw [unique q qm (good.2.2.trans both)]
  exact res

#print axioms wmw_special

end FiveSeedForest
