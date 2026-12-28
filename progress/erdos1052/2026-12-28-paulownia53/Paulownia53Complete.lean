import Paulownia53Visit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- The same full keys and fuel as the original low search. Only the
enumeration of shifted products inside an interval changes. -/
def pwlRun (C : List PnxKey) : ℕ → OrrSearch
  | 0 => paeRun true pnxFermat 0
  | f+1 => fun L j u v J =>
    C.contains (f+1,L,j,u,v,J) ||
      orrRun (pwlVisit (pwlRun C f) j u v J) L j u v

def pwlTask (C : List PnxKey) : PnxKey → Bool
  | (f,L,j,u,v,J) => pwlRun C f L j u v J

def pwlBlock (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey) (path : List Bool) : Bool :=
  pnxPart (olvWrap true h (pwlRun C 6 22000)) true h M path

theorem pwl_run (C : List PnxKey) (f : ℕ) : pwlRun C f = pnxRun true C f := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [pwlRun, pnxRun, ih, pwl_visit]

variable {C : List PnxKey} {t : PnxKey} {h : ChvVector} {M : List (List ℕ)}
    {path : List Bool}

/-- Newly certified keys can be combined with earlier pnxDone proofs. -/
theorem pwl_done (ready : pnxReady true C) (test : pwlTask C t = true) :
    pnxDone true t = true := by
  apply pnx_done ready
  obtain ⟨f,L,j,u,v,J⟩ := t
  rw [pwlTask, pwl_run] at test
  exact test

/-- A fast decision proves the unchanged path statement. All original
joins, pilot results and the root transfer are still applicable. -/
theorem pwl_block (ready : pnxReady true C) (test : pwlBlock h M C path = true) :
    pnxPiece true h M path = true := by
  apply pnx_block ready
  rw [pwlBlock, pwl_run] at test
  exact test

#print axioms pwl_run
#print axioms pwl_done
#print axioms pwl_block

end FiveSeedForest
