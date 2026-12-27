import CytisusRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cytFlags (b : Bool) := (cymBlocks 53 b).foldl (· ∪ ·) cwlFlags

/-- A successful walk finds an assignment missing from the proposed table. -/
def cytWalk (b : Bool) (v : ChvVector) (C : Finset ℕ) :
    List (Finset ℕ) → Finset ℕ → Finset ℕ → Bool
  | [], _, E => decide ((v, C, E) ∉ cytRows b)
  | P :: ps, F, E => decide (∃ D ∈ P.powerset,
      cynTests 53 b b v C (F ∪ P) (E ∪ D) ∧
      cytWalk b v C ps (F ∪ P) (E ∪ D) = true)

abbrev cytMiss (b : Bool) (v : ChvVector) : Prop :=
  cynInitial 53 b b v ∧
  ∃ C ∈ ({7,31,127} : Finset ℕ).powerset, (b = true → 31 ∉ C) ∧
    cynOuter 53 b b v C ∧ ∃ E ∈ cwlFlags.powerset, cynTests 53 b b v C cwlFlags E ∧
      cytWalk b v C (cymBlocks 53 b) cwlFlags E = true

variable {b : Bool} {v : ChvVector} {C X : Finset ℕ}

theorem cyt_walk (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cynTests 53 b b v C F (X ∩ F))
    (ps : List (Finset ℕ)) (F : Finset ℕ) (sub : cwlFlags ⊆ F)
    (miss : (v, C, X ∩ ps.foldl (· ∪ ·) F) ∉ cytRows b) :
    cytWalk b v C ps F (X ∩ F) = true := by
  induction ps generalizing F with
  | nil =>
    rw [cytWalk, decide_eq_true_eq]
    exact miss
  | cons P ps ih =>
    have next : cwlFlags ⊆ F ∪ P := sub.trans subset_union_left
    rw [cytWalk, decide_eq_true_eq]
    refine ⟨X ∩ P, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← inter_union_distrib_left]
    exact ⟨test _ next, ih _ next miss⟩

theorem cyt_sound (check : ¬ cytMiss b v) (ini : cynInitial 53 b b v)
    (sub : C ⊆ {7,31,127}) (no31 : b = true → 31 ∉ C)
    (out : cynOuter 53 b b v C)
    (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cynTests 53 b b v C F (X ∩ F)) :
    (v, C, X ∩ cytFlags b) ∈ cytRows b := by
  by_contra miss
  exact check ⟨ini, C, mem_powerset.mpr sub, no31, out, X ∩ cwlFlags,
    mem_powerset.mpr inter_subset_right, test _ (Subset.refl _),
    cyt_walk test _ _ (Subset.refl _) miss⟩

#print axioms cyt_walk
#print axioms cyt_sound

end FiveSeedForest
