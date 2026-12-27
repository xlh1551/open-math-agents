import CypripediumTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- The first three keys are tested separately. The next blocks successively
refine the intersection with the same paid key set. -/
def cymbBlocks (a : Bool) : List (Finset ℕ) :=
  if a then
    [{157,163,151},{271,373,577},{607,631,1291},{1087,2311,3001}]
  else
    [{157,163,151},{271,241,373},{577,607,631},{967,1291,1087}]

/-- True if some continuation passes all comparison tests. -/
def cymbWalk (t : ℕ) (a b : Bool) (v : ChvVector) (C : Finset ℕ) :
    List (Finset ℕ) → Finset ℕ → Finset ℕ → Bool
  | [], _, _ => true
  | P :: ps, F, E => decide (∃ D ∈ P.powerset,
      cypdTests t a b v C (F ∪ P) (E ∪ D) ∧
      cymbWalk t a b v C ps (F ∪ P) (E ∪ D) = true)

abbrev cymbValid (t : ℕ) (a b : Bool) (v : ChvVector) : Prop :=
  cypdInitial t a b v ∧
  ∃ C ∈ ({7,31,127} : Finset ℕ).powerset, (b = true → 31 ∉ C) ∧
    cypdOuter t a b v C ∧ ∃ E ∈ cwlFlags.powerset, cypdTests t a b v C cwlFlags E ∧
      cymbWalk t a b v C (cymbBlocks a) cwlFlags E = true

variable {t n : ℕ} {a b : Bool} {v : ChvVector} {C X S : Finset ℕ}

theorem cymb_walk (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cypdTests t a b v C F (X ∩ F))
    (ps : List (Finset ℕ)) (F : Finset ℕ) (sub : cwlFlags ⊆ F) :
    cymbWalk t a b v C ps F (X ∩ F) = true := by
  induction ps generalizing F with
  | nil => rfl
  | cons P ps ih =>
    have next : cwlFlags ⊆ F ∪ P := sub.trans subset_union_left
    rw [cymbWalk, decide_eq_true_eq]
    refine ⟨X ∩ P, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← inter_union_distrib_left]
    exact ⟨test _ next, ih _ next⟩

theorem cymb_valid (ini : cypdInitial t a b v) (sub : C ⊆ {7,31,127})
    (no31 : b = true → 31 ∉ C) (out : cypdOuter t a b v C)
    (test : ∀ F : Finset ℕ, cwlFlags ⊆ F → cypdTests t a b v C F (X ∩ F)) :
    cymbValid t a b v :=
  ⟨ini, C, mem_powerset.mpr sub, no31, out, X ∩ cwlFlags, mem_powerset.mpr inter_subset_right,
   test _ (Subset.refl _), cymb_walk test _ _ (Subset.refl _)⟩

#print axioms cymb_walk
#print axioms cymb_valid

end FiveSeedForest
