import Phlox53Scan

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- Preserve the unrestricted fallback if the residue guard fails. -/
def phxAll (test : ℕ → ℕ → Bool) (lo top c : ℕ) (V : List ℕ) : Bool :=
  if prlGuard V then
    (List.range c).all fun a =>
      let i := a+1
      top.blt (2^i) || phxGen (test i) lo top (Nat.log2 top+1) (2^i) V
  else oxsAll test lo top c V

theorem phx_all {test : ℕ → ℕ → Bool} {V : List ℕ} (sorted : V.Pairwise (· ≤ ·))
    (accept : ∀ i x, x%3 ≠ 2 → test i x = true) (lo top c : ℕ) :
    phxAll test lo top c V = oxsAll test lo top c V := by
  unfold phxAll
  by_cases checked : prlGuard V = true
  · rw [if_pos checked]
    have room : top < 2^(Nat.log2 top+1) := by
      by_cases nz : top = 0
      · subst top
        exact Nat.two_pow_pos _
      exact lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz).mpr le)
    unfold oxsAll
    congr 1
    funext a
    exact congrArg (fun v => top.blt (2^(a+1)) || v)
      (phx_gen (lo := lo) (f := Nat.log2 top+1) sorted (prl_guard checked) (accept (a+1))
        (room.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (a+1)))))
  rw [if_neg checked]

def phxTest (go : OrrSearch) (j u v : ℕ) (J : List ℕ) (i x : ℕ) : Bool :=
  Bool.not (paeFilter false x) || Bool.not (phxFermat (x-1)) ||
    orrChild go j u v J (x-1) i

def phxVisit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) : OrrVisit :=
  fun lo top c => phxAll (phxTest go j u v J) lo top c (oxsPrimes J)

theorem phx_visit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) :
    phxVisit go j u v J = paeVisit false pnxFermat go j u v J := by
  have same : phxTest go j u v J = prlTest go j u v J := by
    funext i x
    rw [phxTest, prlTest, phx_fermat]
  have accept : ∀ i x, x%3 ≠ 2 → prlTest go j u v J i x = true := by
    intro i x bad
    have miss : x%6 ≠ 2 := by omega
    simp [prlTest, paeFilter, miss]
  funext lo top c
  dsimp only [phxVisit]
  rw [same]
  exact phx_all (oxs_sorted J) accept lo top c

/-- The key and continuation depth have the same meaning as in Pandanus53.
The interval, primality and scan optimizations leave the Boolean unchanged. -/
def phxRun (C : List PnxKey) : ℕ → OrrSearch
  | 0 => fun L j u v _ => phxOrr (fun _ _ _ => false) L j u v
  | f+1 => fun L j u v J =>
    C.contains (f+1,L,j,u,v,J) ||
      phxOrr (phxVisit (phxRun C f) j u v J) L j u v

def phxTask (C : List PnxKey) : PnxKey → Bool
  | (f,L,j,u,v,J) => phxRun C f L j u v J

def phxBlock (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey) (path : List Bool) : Bool :=
  pnxPart (olvWrap false h (phxRun C 6 22000)) false h M path

theorem phx_run (C : List PnxKey) (f : ℕ) : phxRun C f = pnxRun false C f := by
  induction f with
  | zero => simp only [phxRun, pnxRun, paeRun, phx_orr]
  | succ f ih => simp only [phxRun, pnxRun, ih, phx_orr, phx_visit]

variable {C : List PnxKey} {t : PnxKey} {h : ChvVector} {M : List (List ℕ)}
    {path : List Bool}

theorem phx_done (ready : pnxReady false C) (test : phxTask C t = true) :
    pnxDone false t = true := by
  apply pnx_done ready
  obtain ⟨f,L,j,u,v,J⟩ := t
  rw [phxTask, phx_run] at test
  exact test

theorem phx_block (ready : pnxReady false C) (test : phxBlock h M C path = true) :
    pnxPiece false h M path = true := by
  apply pnx_block ready
  rw [phxBlock, phx_run] at test
  exact test

#print axioms phx_all
#print axioms phx_visit
#print axioms phx_run
#print axioms phx_done
#print axioms phx_block

end FiveSeedForest
