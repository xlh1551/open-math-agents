import Valeriana53Level

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- The nontrivial divisors of e have admissible states. Every
strict divisibility step gives a strict increase in the product order. -/
theorem val_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ∃ b : Bool, lotChosen n S = tulKeys b ∧
    (∀ t : ℕ, t ∣ padicValNat 2 n → t ≠ 1 → valReady b (valState n S t)) ∧
    ∀ t u : ℕ, u ∣ padicValNat 2 n → 3 ≤ t → t < u → t ∣ u →
      valState n S t < valState n S u := by
  have shape := (scl_equality D large cost).1
  obtain ⟨_, vector, keys⟩ := (trx_complete D large cost).2 at60
  change chvVector (sourceForest n S 2) 53 = tmxH50.1 at vector
  obtain ⟨b, sel⟩ : ∃ b : Bool, lotChosen n S = tulKeys b :=
    keys.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have seven := tul_seven D large cost at60
  exact ⟨b, sel, fun _ td ne => val_level D large shape vector seven sel td ne,
    fun _ _ ud big small div => val_strict D shape (ulm_cap b vector sel) ud big small div⟩

#print axioms val_complete

end FiveSeedForest
