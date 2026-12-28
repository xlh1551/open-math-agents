import Thymus53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def tmxCheck (b : Bool) (z : SliEntry) : Bool :=
  stxCheck pnxFermat 6 b z.1 (swxMasks b z.2)

/-- A Pandanus prefix tree can also verify the Statice test when both
ordered catalogues agree, including all child lists. -/
theorem tmx_transfer {b : Bool} {h : ChvVector} {M : List (List ℕ)} {f : ℕ}
    (same : stxCatalogue b M = nrxRows 22000 (nmxCatalogue b M))
    (test : paeCheck pnxFermat f b h M = true) :
    stxCheck pnxFermat f b h M = true := by
  unfold stxCheck
  rw [same]
  exact test

theorem tmx_root {b : Bool} {z : SliEntry}
    (same : stxCatalogue b (swxMasks b z.2) = nrxRows 22000 (nmxCatalogue b (swxMasks b z.2)))
    (root : pnxPiece b z.1 (swxMasks b z.2) [] = true) :
    tmxCheck b z = true :=
  tmx_transfer same (pnx_root root)

variable {n : ℕ} {S : Finset ℕ} {b : Bool} {A : List ℕ}

/-- Use the extra low exclusion of 31 only on the outside set. -/
theorem tmx_reject (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ha : b = true ↔ n.factorization 11 = 2)
    (dis : Disjoint A.toFinset (kdnOutside n S b)) (W : List SliEntry)
    (ready : ∀ z ∈ W, swxReady b z) (tests : ∀ z ∈ W, tmxCheck b z = true)
    (found : ∃ y ∈ W, y.1 = chvVector (sourceForest n S 2) 53 ∧ A ∈ y.2) : False := by
  obtain ⟨y, mem, same, listed⟩ := found
  obtain ⟨B, pick, sep⟩ := swx_mask listed dis
  have valid : stxReady b (chvVector (sourceForest n S 2) 53,swxMasks b y.2) := by
    rw [←same]
    exact ready y mem
  have pass : stxCheck pnxFermat 6 b (chvVector (sourceForest n S 2) 53)
      (swxMasks b y.2) = true := by
    rw [←same]
    exact tests y mem
  exact stx_reject (n := n) (S := S) (b := b) (A := B) (M := swxMasks b y.2)
    (more := pnxFermat) (f := 6) D large cost ha pick sep valid pnx_pass pass

#print axioms tmx_transfer
#print axioms tmx_root
#print axioms tmx_reject

end FiveSeedForest
