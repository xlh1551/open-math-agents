import Primrose53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- Replace just the initial rows and suffix table. All subsequent
choices use the original Pandanus transition. -/
def prmAt (h : ChvVector) (M : List (List ℕ)) : List Bool → Option PnxNode
  | [] => some (prmRows,prmCells,nrxSlots false (fmtBits h),1,1,[],M)
  | bit::path => pnxStep (nmxNum false h) (nmxDen false h) bit (prmAt h M path)

def prmBlock (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey) (path : List Bool) : Bool :=
  pnxValue (olvWrap false h (phxRun C 6 22000)) (nmxNum false h) (nmxDen false h) (prmAt h M path)

theorem prm_at (h : ChvVector) (path : List Bool) :
    prmAt h (ppvMasks false) path = pnxAt false h (ppvMasks false) path := by
  induction path with
  | nil => rw [prmAt, pnxAt, prm_table.2, prm_table.1]
  | cons bit path ih => rw [prmAt, pnxAt, ih]

variable {C : List PnxKey} {t : PnxKey} {h : ChvVector} {path : List Bool}

/-- Key decisions do not use the initial table. -/
theorem prm_done (ready : pnxReady false C) (test : phxTask C t = true) :
    pnxDone false t = true :=
  phx_done ready test

theorem prm_block (ready : pnxReady false C) (test : prmBlock h (ppvMasks false) C path = true) :
    pnxPiece false h (ppvMasks false) path = true := by
  apply phx_block ready
  rw [prmBlock, prm_at] at test
  exact test

#print axioms prm_at
#print axioms prm_done
#print axioms prm_block

end FiveSeedForest
