import Ulmus53Allocation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n t u : ℕ} {S : Finset ℕ}

/-- At index sixty, two distinct prime factors of the binary exponent
force exactly the fourteen mandatory keys. Each forest has one spare
label and its complement has just the other, in one of the two orders. -/
theorem ulm_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tp : t.Prime) (up : u.Prime) (td : t ∣ padicValNat 2 n)
    (ud : u ∣ padicValNat 2 n) (ne : t ≠ u) :
    let H := anchorForest n S
    let K := arnForest n S t
    let W := arnForest n S u
    let A := tlxU.toFinset
    lotChosen n S = A ∧
      ((ulmSplit H A K 17 53 ∧ ulmSplit H A W 53 17) ∨
       (ulmSplit H A K 53 17 ∧ ulmSplit H A W 17 53)) := by
  intro H K W A
  have shape := (scl_equality D large cost).1
  obtain ⟨_, vector, keys⟩ := (trx_complete D large cost).2 at60
  change chvVector (sourceForest n S 2) 53 = tmxH50.1 at vector
  obtain ⟨b, sel⟩ : ∃ b : Bool, lotChosen n S = tulKeys b :=
    keys.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have seven := tul_seven D large cost at60
  have lt := (tul_divisor D seven td tp.ne_one).1
  have lu := (tul_divisor D seven ud up.ne_one).1
  have split := ulm_allocation (tus_complete D shape td).1 (tus_complete D shape ud).1
    (tus_prime_disjoint D tp up td ud ne) (ulm_cap b vector sel)
    (ulm_spare D shape tp td (by omega)) (ulm_spare D shape up ud (by omega))
  obtain ⟨rfl, both⟩ := split
  change lotChosen n S = A at sel
  rw [sel] at both
  exact ⟨sel, both⟩

#print axioms ulm_complete

end FiveSeedForest
