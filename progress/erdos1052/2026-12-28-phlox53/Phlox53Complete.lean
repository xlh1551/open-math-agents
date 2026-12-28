import Phlox53Exact
import Phlox53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S O : Finset ℕ} {A : List ℕ}

/-- The split paths of tasks 2750, 3021 and 4004 in newest-choice-first order. -/
def phxA := [true,true,false,true,false,true,true,true,true,true,true,true]
def phxB := [false,true,true,true,true,false,true,true,true,true,true,true]
def phxC := [false,true,false,true,true,false,true,true,true,true,true,true]

def phxSetA : Finset ℕ := {37,43,73,241,373,577,607,967,1153,1213}
def phxSetB : Finset ℕ := {37,43,73,241,373,577,631,967,1087,1153}
def phxSetC : Finset ℕ := {37,43,73,241,373,577,631,967,1153}

theorem phx_records :
    phxRecord (phxPoint phxA) phxSetA ∧ phxRecord (phxPoint phxB) phxSetB ∧
    phxRecord (phxPoint phxC) phxSetC := by
  decide +kernel

/-- All other branches through the first twelve catalogue rows have
been excluded. The outside set and mask remain fixed through the splits. -/
theorem phx_front (start : phxLive O A [])
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A phxA ∨ phxLive O A phxB ∨ phxLive O A phxC := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  have s1 := take start psf13_t04025
  have s2 := take s1 psf13_t04023
  have s3 := take s2 psf13_t04021
  have s4 := take s3 psf13_t04019
  have s5 := take s4 psf13_t04017
  have s6 := take s5 psf13_t04015
  rcases phx_next s6 with b7|a7
  · right
    have b8 := take b7 psf13_t04012
    have b9 := take b8 psf13_t04010
    rcases phx_next b9 with c10|b10
    · exact Or.inr (skip (take c10 psf13_t04007) psf13_t04005)
    exact Or.inl (skip (take b10 psf13_t03024) psf13_t03022)
  have a8 := skip a7 psf13_t02759
  have a9 := take a8 psf13_t02757
  have a10 := skip a9 psf13_t02755
  exact Or.inl (take (take a10 psf13_t02753) psf13_t02751)

/-- Each unresolved path specifies the whole set of outside primes
below 1214. A successful decision eliminates its corresponding set. -/
theorem phx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let W := nrxPrefix (kdnOutside n S false) 1214
    (W = phxSetA ∧ phxPiece phxA ≠ true) ∨
      (W = phxSetB ∧ phxPiece phxB ≠ true) ∨
      (W = phxSetC ∧ phxPiece phxC ≠ true) := by
  intro W
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  rcases phx_front start reject with a|b|c
  · exact Or.inl ⟨phx_exact D large shape cost (node := phxPoint phxA) (A := A)
        a phx_records.1, reject phxA a⟩
  · exact Or.inr (Or.inl ⟨phx_exact D large shape cost (node := phxPoint phxB) (A := A)
        b phx_records.2.1, reject phxB b⟩)
  exact Or.inr (Or.inr ⟨phx_exact D large shape cost (node := phxPoint phxC) (A := A)
        c phx_records.2.2, reject phxC c⟩)

theorem phx_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true ∨ phxPiece phxB ≠ true ∨ phxPiece phxC ≠ true := by
  rcases phx_complete D large shape cost with a|b|c
  · exact Or.inl a.2
  · exact Or.inr (Or.inl b.2)
  exact Or.inr (Or.inr c.2)

theorem phx_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    {37,43,73,241,373,577,967,1153} ⊆ kdnOutside n S false := by
  apply Subset.trans _ (show nrxPrefix (kdnOutside n S false) 1214 ⊆ kdnOutside n S false from
    filter_subset _ _)
  rcases phx_complete D large shape cost with a|b|c
  · rw [a.1]
    decide +kernel
  · rw [b.1]
    decide +kernel
  rw [c.1]
  decide +kernel

#print axioms phx_records
#print axioms phx_front
#print axioms phx_complete
#print axioms phx_pending
#print axioms phx_forced

end FiveSeedForest
