import CryptanthusTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- The first three keys are tested separately. The next blocks successively
refine the intersection with the same paid key set. -/
def cymBlocks (t : ℕ) (a : Bool) : List (Finset ℕ) :=
  if t = 41 then []
  else if a then
    [{157,211,151},{271,373,577},{607,631,1291},{1801,1087,2311},{3001,4027,2887}]
  else
    [{157,211,151},{271,241,373},{577,607,631},{967,1291,1801},{1087,2311,3001}]

abbrev cymFinal (t : ℕ) (a b : Bool) (v : ChvVector) (E : Finset ℕ) : Prop :=
  t = 53 ∧ a = true ∧ b = true ∧
    ((v = (1,3,2,1,3) ∧ E = {37,67,157,271,373,607,631,1087}) ∨
     (v = (0,2,3,1,4) ∧ E = {37,67,157,151,271,607,631}))

/-- True if some continuation passes all comparison tests and ends
outside the two separately analysed terminal cases. -/
def cymWalk (t : ℕ) (a b : Bool) (v : ChvVector) (C : Finset ℕ) :
    List (Finset ℕ) → Finset ℕ → Finset ℕ → Bool
  | [], _, E => decide (¬ cymFinal t a b v E)
  | P :: ps, F, E => decide (∃ D ∈ P.powerset,
      cypTests t a b v C (F ∪ P) (E ∪ D) ∧
      cymWalk t a b v C ps (F ∪ P) (E ∪ D) = true)

abbrev cymValid (t : ℕ) (a b : Bool) (v : ChvVector) : Prop :=
  cypInitial t a b v ∧
  ∃ C ∈ ({7,31,127} : Finset ℕ).powerset, (b = true → 31 ∉ C) ∧
    cypOuter t a b v C ∧ ∃ E ∈ cwlFlags.powerset, cypTests t a b v C cwlFlags E ∧
      cymWalk t a b v C (cymBlocks t a) cwlFlags E = true

variable {t n : ℕ} {a b : Bool} {v : ChvVector} {C X S : Finset ℕ}

theorem cym_walk (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cypTests t a b v C F (X ∩ F))
    (ps : List (Finset ℕ)) (F : Finset ℕ) (sub : cwlFlags ⊆ F)
    (miss : ¬ cymFinal t a b v (X ∩ ps.foldl (· ∪ ·) F)) :
    cymWalk t a b v C ps F (X ∩ F) = true := by
  induction ps generalizing F with
  | nil =>
    rw [cymWalk, decide_eq_true_eq]
    exact miss
  | cons P ps ih =>
    have next : cwlFlags ⊆ F ∪ P := sub.trans subset_union_left
    rw [cymWalk, decide_eq_true_eq]
    refine ⟨X ∩ P, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← inter_union_distrib_left]
    exact ⟨test _ next, ih _ next miss⟩

theorem cym_valid (ini : cypInitial t a b v) (sub : C ⊆ {7,31,127})
    (no31 : b = true → 31 ∉ C) (out : cypOuter t a b v C)
    (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cypTests t a b v C F (X ∩ F))
    (miss : ¬ cymFinal t a b v (X ∩ (cymBlocks t a).foldl (· ∪ ·) cwlFlags)) :
    cymValid t a b v :=
  ⟨ini, C, mem_powerset.mpr sub, no31, out, X ∩ cwlFlags, mem_powerset.mpr inter_subset_right,
   test _ (Subset.refl _), cym_walk test _ _ (Subset.refl _) miss⟩

theorem cym_flags :
    (cymBlocks 53 true).foldl (· ∪ ·) cwlFlags =
      {37,43,67,157,211,151,271,373,577,607,631,1291,1801,1087,2311,3001,4027,2887} := by decide +kernel

#print axioms cym_walk
#print axioms cym_valid
#print axioms cym_flags

end FiveSeedForest
