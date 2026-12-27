import DimorphothecaComplete

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

abbrev DplRow := ChvVector × Finset ℕ

/-- The charge vector and all the small paid terminals in the binary forest. -/
def dplLow : List DplRow := [
  ((0,1,3,2,5), {67,151,157,211,607,631,3001,3391}),
  ((0,1,3,2,5), {67,151,157,211,607,631,3001,3391,10111}),
  ((0,3,3,3,2), {67,151,157,607,631,1087,1291,3391}),
  ((0,3,3,3,2), {67,151,157,607,631,1087,1291,3391,13567}),
  ((0,3,3,3,2), {67,151,157,607,631,1087,1801,3391,4027}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167,10111}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167,10111,13567}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167,10111,16747}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167,13567}),
  ((0,3,3,3,2), {67,151,211,271,607,3391,5167,16747}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,10111}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,10111,13567}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,13567}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,2887,3391,16747}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3001,3391}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3001,3391,13567}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3001,3391,16111}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3391,4027}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3391,4027,10111}),
  ((0,3,3,3,2), {67,151,211,271,631,1087,3391,4027,12007}),
  ((0,3,3,3,2), {67,157,211,607,631,1087,3391,4027,5167}),
  ((1,1,2,4,3), {37,43,151,211,271,631,3391,10111,13567}),
  ((1,2,1,2,5), {37,43,211,271,631,1087,3391}),
  ((1,2,1,2,5), {37,43,211,271,631,1087,3391,10111}),
  ((1,4,3,1,2), {37,43,67,151,157,607,631,1087,2311}),
  ((1,4,3,1,2), {37,43,67,151,157,607,631,1087,2311,3391}),
  ((1,4,3,1,2), {37,43,67,151,157,607,631,1087,2311,13567}),
  ((1,4,3,1,2), {37,43,67,151,211,271,631,1087,5167}),
  ((1,4,3,1,2), {37,43,67,151,211,271,631,1087,5167,10111}),
  ((2,2,3,2,2), {37,43,67,151,157,211,373,607,631,3391})]

def dplHigh : List DplRow := [
  ((0,1,2,2,6), {151,157,211,271,607,3391}),
  ((0,1,2,2,6), {151,157,211,271,607,3391,10111}),
  ((0,2,2,5,2), {37,151,157,211,271,1087,3391,10111}),
  ((0,2,2,5,2), {37,151,157,211,271,1087,3391,10111,13567}),
  ((0,3,2,3,3), {67,271,607,631,1087,3391,4027}),
  ((0,3,2,3,3), {67,271,607,631,1087,3391,4027,10111}),
  ((0,3,2,3,3), {67,271,607,631,1087,3391,4027,10111,13567}),
  ((0,3,2,3,3), {67,271,607,631,1087,3391,4027,10111,16747}),
  ((0,3,2,3,3), {67,271,607,631,1087,3391,4027,13567}),
  ((0,5,3,2,1), {37,67,151,157,211,271,1087,1291,3391}),
  ((0,5,3,2,1), {37,67,151,157,211,271,1087,2311,3391}),
  ((1,4,2,1,3), {37,43,67,271,607,631,2311,3391,10111}),
  ((1,4,2,1,3), {37,43,151,157,271,631,1087,2311,3391,10111}),
  ((1,4,3,1,2), {43,151,157,271,607,631,2311,3391,5167}),
  ((3,3,2,2,1), {43,67,151,271,607,967,1087,3391}),
  ((3,3,2,2,1), {43,67,151,271,607,967,1087,3391,10111}),
  ((3,3,2,2,1), {43,67,151,271,607,967,1087,3391,10111,13567}),
  ((3,3,2,2,1), {43,67,151,271,607,967,1087,3391,13567})]

def dplRows (b : Bool) : List DplRow := if b then dplLow else dplHigh

def dplLater (b : Bool) : List ℕ := ctoFiftyThree.filter fun q => decide (q ∉ cytFlags b)

abbrev dplFits (v : ChvVector) (V : Finset ℕ) : Prop :=
  ∀ s ∈ crlLabels 53, cypDebit false V s ≤ crwH 53 v s

abbrev dplTests (b : Bool) (v : ChvVector) (V : Finset ℕ) : Prop :=
  let S := crlLabels 53
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  let r := csmRatio m M
  let g := fun s => crwH 53 v s - cypDebit false V s
  dplFits v V ∧
    dgtFixed S b b m * r ≤ cwlBound m b * (∏ q ∈ V, cwlB q) ∧
    ctoFloor b * ((∏ q ∈ V, ctiY false q) * (32767/32769)^(∑ s ∈ S, g s)) ≤ r * (1+1/2^30)

/-- Search for a missing assignment. In the include branch, a single
exceeded coordinate rules out every possible continuation. -/
def dplMiss (b : Bool) (v : ChvVector) : List ℕ → Finset ℕ → Bool
  | [], U => decide (dplTests b v U ∧ (v,U) ∉ dplRows b)
  | q :: qs, U => dplMiss b v qs U ||
      (decide (dplFits v (insert q U)) && dplMiss b v qs (insert q U))

variable {b : Bool} {v : ChvVector} {U V : Finset ℕ}

theorem dpl_walk (tests : dplTests b v V) (miss : (v,V) ∉ dplRows b)
    (qs : List ℕ) (sub : U ⊆ V) (cover : ∀ p ∈ V, p ∈ U ∨ p ∈ qs) :
    dplMiss b v qs U = true := by
  induction qs generalizing U with
  | nil =>
    have eq : U = V := Subset.antisymm sub fun p pm =>
      (cover p pm).resolve_right (List.not_mem_nil)
    rw [eq, dplMiss, decide_eq_true_eq]
    exact ⟨tests, miss⟩
  | cons q qs ih =>
    rw [dplMiss, Bool.or_eq_true]
    by_cases hit : q ∈ V
    · right
      have step : insert q U ⊆ V := insert_subset hit sub
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun s sm => le_trans ?_ (tests.1 s sm), ih step ?_⟩
      · exact sum_le_sum_of_subset (f := fun q => cruMult false q s) step
      intro p pm
      rcases cover p pm with h|h
      · exact Or.inl (mem_insert_of_mem h)
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl (mem_insert_self _ _)
      exact Or.inr h
    left
    refine ih sub ?_
    intro p pm
    rcases cover p pm with h|h
    · exact Or.inl h
    rcases List.mem_cons.mp h with rfl|h
    · exact (hit pm).elim
    exact Or.inr h

#print axioms dpl_walk

end FiveSeedForest
