import Pandanus53Cache
import Pandanus53Path

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- A split path with the ordinary depth-six continuation. -/
def pnxPiece (b : Bool) (h : ChvVector) (M : List (List ℕ)) (path : List Bool) : Bool :=
  pnxPart (olvWrap b h (paeRun b pnxFermat 6 22000)) b h M path

/-- An executable local task can consult a finite list of earlier results. -/
def pnxBlock (b : Bool) (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey)
    (path : List Bool) : Bool :=
  pnxPart (olvWrap b h (pnxRun b C 6 22000)) b h M path

variable {b : Bool} {h : ChvVector} {M : List (List ℕ)} {C : List PnxKey}
    {path : List Bool}

theorem pnx_block (ready : pnxReady b C) (test : pnxBlock b h M C path = true) :
    pnxPiece b h M path = true := by
  rw [pnxBlock, pnx_run ready] at test
  exact test

theorem pnx_join (skip : pnxPiece b h M (false::path) = true)
    (take : pnxPiece b h M (true::path) = true) :
    pnxPiece b h M path = true :=
  pnx_part skip take

theorem pnx_root (root : pnxPiece b h M [] = true) :
    paeCheck pnxFermat 6 b h M = true :=
  pnx_start root

/-- Exercise both child tasks and the join on a small actual row. -/
theorem pnx_example :
    paeCheck pnxFermat 6 true (1,2,6,2,1) (mmxLowGroups[6]!).2 = true := by
  apply pnx_root
  apply pnx_join
  · apply pnx_block (pnx_nil true)
    decide +kernel
  · apply pnx_block (pnx_nil true)
    decide +kernel

/-- A decision for the actual row contradicts the continuation transfer. -/
theorem pnx_complete {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (shape : S = crlLabels 53)
    (cost : oddCost S (sourceForest n S 2) = 12) (ha : b = true ↔ n.factorization 11 = 2)
    (transfer : ∀ finish : NglFinish,
      nglCheck (olvWrap b h finish) b h M = true → olvReached finish b n S 22000)
    (root : pnxPiece b h M [] = true) : False :=
  pae_reject D large shape cost ha pnx_pass 6 (transfer _ (pnx_root root))

#print axioms pnx_block
#print axioms pnx_join
#print axioms pnx_root
#print axioms pnx_example
#print axioms pnx_complete

end FiveSeedForest
