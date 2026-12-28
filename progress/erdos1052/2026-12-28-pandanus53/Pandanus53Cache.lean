import Pandanus53Fermat

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- The key includes every argument of the adaptive search after fixing
the branch and the necessary primality test. J keeps its execution order. -/
abbrev PnxKey := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

def pnxDone (b : Bool) : PnxKey → Bool
  | (f,L,j,u,v,J) => paeRun b pnxFermat f L j u v J

def pnxReady (b : Bool) (C : List PnxKey) : Prop :=
  ∀ t ∈ C, pnxDone b t = true

/-- At positive fuel only an exact match on a certified key can skip
an entire subtree. At zero fuel the regular terminal cuts are cheap. -/
def pnxRun (b : Bool) (C : List PnxKey) : ℕ → OrrSearch
  | 0 => paeRun b pnxFermat 0
  | f+1 => fun L j u v J =>
    C.contains (f+1,L,j,u,v,J) ||
      orrRun (paeVisit b pnxFermat (pnxRun b C f) j u v J) L j u v

def pnxTask (b : Bool) (C : List PnxKey) : PnxKey → Bool
  | (f,L,j,u,v,J) => pnxRun b C f L j u v J

variable {b : Bool} {C : List PnxKey} {t : PnxKey}

theorem pnx_nil (b : Bool) : pnxReady b [] := by
  intro t m
  exact (List.not_mem_nil m).elim

theorem pnx_cons (one : pnxDone b t = true) (all : pnxReady b C) :
    pnxReady b (t::C) := by
  intro s m
  rcases List.mem_cons.mp m with eq|later
  · exact eq.symm ▸ one
  exact all s later

theorem pnx_run (ready : pnxReady b C) (f : ℕ) :
    pnxRun b C f = paeRun b pnxFermat f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    funext L j u v J
    rw [pnxRun, ih]
    change (C.contains (f+1,L,j,u,v,J) || paeRun b pnxFermat (f+1) L j u v J) =
      paeRun b pnxFermat (f+1) L j u v J
    by_cases hit : (f+1,L,j,u,v,J) ∈ C
    · rw [List.contains_iff_mem.mpr hit, Bool.true_or]
      exact (ready _ hit).symm
    have miss : C.contains (f+1,L,j,u,v,J) = false := by simpa using hit
    rw [miss, Bool.false_or]

theorem pnx_done (ready : pnxReady b C) (test : pnxTask b C t = true) :
    pnxDone b t = true := by
  obtain ⟨f,L,j,u,v,J⟩ := t
  rw [pnxTask, pnx_run ready] at test
  exact test

#print axioms pnx_nil
#print axioms pnx_cons
#print axioms pnx_run
#print axioms pnx_done

end FiveSeedForest
