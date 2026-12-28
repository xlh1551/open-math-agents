import Orris53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n lo top c p L j u v : ℕ} {S Y O : Finset ℕ} {b : Bool} {J : List ℕ}
    {go : OrrSearch}

/-- Above the prefix cutoff, reuse the verified finite catalogue wherever
the upper endpoint still lies in its domain. -/
def osxVisit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) : OrrVisit :=
  fun lo top c =>
    decide (top ≤ 58000) && myxUniverse.all fun x =>
      x.1.blt lo || Bool.not (x.1.blt top) || c.blt x.2.1 ||
      Bool.not (x.2.2.all fun q => J.contains q) || orrChild go j u v J x.1 x.2.1

theorem osx_visit (cover : myxCover (O.filter fun p => p < 58000) myxUniverse)
    (free : nerFree O Y J.toFinset) (step : orrStep O Y J.toFinset S lo top c p)
    (test : osxVisit go j u v J lo top c = true) :
    orrChild go j u v J p (branchCost p) = true := by
  obtain ⟨pm,least,low,high,_,_,_,cost,_⟩ := step
  rw [osxVisit, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨C,row,kids⟩ := cover p (mem_filter.mpr ⟨(mem_sdiff.mp pm).1, high.trans test.1⟩)
  have all : (C.all fun q => J.contains q) = true := by
    apply List.all_eq_true.mpr
    intro q qm
    obtain ⟨m,lt,dv⟩ := kids q qm
    have qmY : q ∈ Y := by
      by_contra miss
      exact lt.not_ge (least q (mem_sdiff.mpr ⟨(mem_filter.mp m).1,miss⟩))
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (free.2 p pm q qmY dv))
  have hit := List.all_eq_true.mp test.2 _ row
  have lt : p.blt top = true := by rw [Nat.blt_eq]; exact high
  simpa only [ger_blt low, lt, ger_blt cost, all, Bool.not_true, Bool.false_or] using hit

def osxRun : ℕ → OrrSearch
  | 0 => fun L j u v _ => orrRun (fun _ _ _ => false) L j u v
  | f+1 => fun L j u v J => orrRun (osxVisit (osxRun f) j u v J) L j u v

/-- A viable nonempty interval must still be checked when the fuel
runs out. In that case osxRun can succeed only via a contradiction in
the short tests, a zero budget for the next prime, or an empty interval. -/
theorem osx_sound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (cover : myxCover ((kdnOutside n S b).filter fun p => p < 58000) myxUniverse)
    (f : ℕ) (state : orrState n S b Y L j u v J.toFinset)
    (test : osxRun f L j u v J = true) : False := by
  induction f generalizing Y L j u v J with
  | zero =>
    rw [osxRun] at test
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := orr_complete D large shape ha hb state test
    exact Bool.false_ne_true bad
  | succ f ih =>
    rw [osxRun] at test
    obtain ⟨lo,top,c,p,_,room,step,visit⟩ := orr_complete D large shape ha hb state test
    have next := orr_next D state step room
    obtain ⟨_,tail,_⟩ := state
    have tested := osx_visit cover tail.2.2.1 step visit
    exact ih next tested

#print axioms osx_visit
#print axioms osx_sound

end FiveSeedForest
