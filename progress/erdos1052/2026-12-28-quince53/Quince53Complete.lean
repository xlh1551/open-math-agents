import Quince53Prefix
import Quince53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S O : Finset ℕ} {A : List ℕ}

/-- Reverse paths for the two remaining subtrees of case C, tasks 3237 and 3877. -/
def qncD := [true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true]
def qncE := [true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true]

def qncSetD : Finset ℕ :=
  {37,43,73,241,373,577,631,967,1153,1291,1801,1933,2311,2887,3001,3343}
def qncSetE : Finset ℕ :=
  {37,43,73,241,373,577,631,967,1153,1291,1801,1933,2311,2887,3001,4027,4597,4621}

theorem qnc_records :
    qncRecord 3391 (phxPoint qncD) qncSetD ∧ qncRecord 4663 (phxPoint qncE) qncSetE := by
  decide +kernel

/-- The surviving prefixes agree on every row up to the choice of 3343.
Omitting 3343 leaves four more forced choices. -/
theorem qnc_front (start : phxLive O A phxC)
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A qncD ∨ phxLive O A qncE := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  have s13 := take start psf13_t04003
  have s14 := skip s13 psf13_t04001
  have s15 := take s14 psf13_t03999
  have s16 := take s15 psf13_t03997
  have s17 := take s16 psf13_t03995
  have s18 := take s17 psf13_t03993
  have s19 := take s18 psf13_t03915
  have s20 := skip s19 psf13_t03913
  have s21 := skip s20 psf13_t03911
  rcases phx_next s21 with e22|d22
  · have e23 := skip e22 psf13_t03908
    have e24 := take e23 psf13_t03906
    have e25 := take e24 psf13_t03896
    exact Or.inr (take e25 psf13_t03878)
  exact Or.inl d22

/-- Each alternative couples an exact prefix of the outside primes
with failure of its own subtree decision. -/
theorem qnc_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214 = phxSetA ∧ phxPiece phxA ≠ true) ∨
      (nrxPrefix O 3391 = qncSetD ∧ phxPiece qncD ≠ true) ∨
      (nrxPrefix O 4663 = qncSetE ∧ phxPiece qncE ≠ true) := by
  intro O
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  rcases phx_front start reject with a|b|c
  · exact Or.inl ⟨phx_exact D large shape cost (node := phxPoint phxA) (A := A)
        a phx_records.1, reject phxA a⟩
  · exact (reject phxB b psf13_t03021).elim
  right
  rcases qnc_front c reject with d|e
  · exact Or.inl ⟨qnc_exact D large shape cost (L := 3391) (node := phxPoint qncD)
        (A := A) (by decide) d qnc_records.1, reject qncD d⟩
  exact Or.inr ⟨qnc_exact D large shape cost (L := 4663) (node := phxPoint qncE)
      (A := A) (by decide) e qnc_records.2, reject qncE e⟩

theorem qnc_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true ∨ phxPiece qncD ≠ true ∨ phxPiece qncE ≠ true := by
  rcases qnc_cases D large shape cost with a|d|e
  · exact Or.inl a.2
  · exact Or.inr (Or.inl d.2)
  exact Or.inr (Or.inr e.2)

/-- If 631 is outside then six further primes are forced. The choice
of 3343 determines which of the two remaining C subtrees must fail. -/
theorem qnc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    631 ∈ O → {1291,1801,1933,2311,2887,3001} ⊆ O ∧
      ((3343 ∈ O ∧ phxPiece qncD ≠ true) ∨
       (3343 ∉ O ∧ 3391 ∉ O ∧ {4027,4597,4621} ⊆ O ∧ phxPiece qncE ≠ true)) := by
  intro O known
  have sub (L : ℕ) (W : Finset ℕ) (eq : nrxPrefix O L = W) : W ⊆ O :=
    eq ▸ (show nrxPrefix O L ⊆ O from filter_subset _ _)
  have miss (L p : ℕ) (W : Finset ℕ) (eq : nrxPrefix O L = W)
      (lt : p < L) (out : p ∉ W) : p ∉ O := by
    intro pm
    have small : p ∈ nrxPrefix O L := mem_filter.mpr ⟨pm,lt⟩
    rw [eq] at small
    exact out small
  rcases qnc_cases D large shape cost with a|d|e
  · exact (miss 1214 631 phxSetA a.1 (by decide) (by decide) known).elim
  · have inc := sub 3391 qncSetD d.1
    exact ⟨Subset.trans (by decide) inc, Or.inl ⟨inc (by decide),d.2⟩⟩
  have inc := sub 4663 qncSetE e.1
  exact ⟨Subset.trans (by decide) inc, Or.inr
    ⟨miss 4663 3343 qncSetE e.1 (by decide) (by decide),
     miss 4663 3391 qncSetE e.1 (by decide) (by decide),
     Subset.trans (by decide) inc,e.2⟩⟩

#print axioms qnc_records
#print axioms qnc_front
#print axioms qnc_cases
#print axioms qnc_pending
#print axioms qnc_complete

end FiveSeedForest
