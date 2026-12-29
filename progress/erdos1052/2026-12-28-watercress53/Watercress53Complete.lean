import Watercress53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ} {r : VsaRow}

def wcrTest (r : VsaRow) : Bool := wcrRun 28 0 r.2.1 r.2.2 r.1

/-- A successful bounded run excludes the row irrespective of the
size of the putative forest. -/
theorem wcr_complete (D : Data n S) (rm : r ∈ vsaRows) (ok : wcrTest r = true) :
    ¬vsaLive n S r := by
  rintro ⟨W, ready, low, high⟩
  exact wcr_search D 28 ready (fun q _ => Nat.zero_le q) (vsa_rows r rm).2.1 low high ok

theorem wcr_example :
    wcrTest ([17,43,2311,13567],68757868041,68719476736) = true ∧
    wcrRun 4 0 68757868041 68719476736 [17,43,2311,13567] = false := by
  decide +kernel

#print axioms wcr_complete
#print axioms wcr_example

end FiveSeedForest
