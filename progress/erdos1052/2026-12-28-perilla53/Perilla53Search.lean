import Perilla53Visit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- The same cache keys, intervals and continuation depth as the
original high search, with residue pruning inside each interval. -/
def prlRun (C : List PnxKey) : ℕ → OrrSearch
  | 0 => paeRun false pnxFermat 0
  | f+1 => fun L j u v J =>
    C.contains (f+1,L,j,u,v,J) ||
      orrRun (prlVisit (prlRun C f) j u v J) L j u v

def prlTask (C : List PnxKey) : PnxKey → Bool
  | (f,L,j,u,v,J) => prlRun C f L j u v J

def prlBlock (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey) (path : List Bool) : Bool :=
  pnxPart (olvWrap false h (prlRun C 6 22000)) false h M path

theorem prl_run (C : List PnxKey) (f : ℕ) : prlRun C f = pnxRun false C f := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [prlRun, pnxRun, ih, prl_visit]

variable {C : List PnxKey} {t : PnxKey} {h : ChvVector} {M : List (List ℕ)}
    {path : List Bool}

theorem prl_done (ready : pnxReady false C) (test : prlTask C t = true) :
    pnxDone false t = true := by
  apply pnx_done ready
  obtain ⟨f,L,j,u,v,J⟩ := t
  rw [prlTask, prl_run] at test
  exact test

/-- The result is in the original format for pnx_join and the high root. -/
theorem prl_block (ready : pnxReady false C) (test : prlBlock h M C path = true) :
    pnxPiece false h M path = true := by
  apply pnx_block ready
  rw [prlBlock, prl_run] at test
  exact test

#print axioms prl_run
#print axioms prl_done
#print axioms prl_block

end FiveSeedForest
