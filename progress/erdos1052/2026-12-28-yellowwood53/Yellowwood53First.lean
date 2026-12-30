import Yellowwood53Period

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem yyw_period29 (k : ℕ) (hit : 623617 ∣ 17^(512*k)+1) :
    ∃ u : ℕ, Odd u ∧ 512*k = 512*29*u := by
  refine yyw_period (d := 21) (b := 590643) (q := 623617) ?_ ?_ ?_ ?_ ?_ hit
  · exact ⟨10, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide
  decide +kernel

/-- An outside root at 623617 supplied by 17 would force a
forbidden divisor of residue two modulo three. -/
theorem yyw_first (D : Data n S) (large : 17 ≤ padicValNat 2 n) (sm : 17 ∈ S) :
    ¬623617 ∣ crdPower n 17+1 := by
  intro hit
  have level := deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)
  have bad := yyw_transfer level yyw_period29
    (by decide +kernel : 1841153 ∣ 17^(512*29)+1) hit
  exact cne_avoid D (crd_cover D sm) (v := 1841153) (by decide) (by decide) bad

#print axioms yyw_period29
#print axioms yyw_first

end FiveSeedForest
