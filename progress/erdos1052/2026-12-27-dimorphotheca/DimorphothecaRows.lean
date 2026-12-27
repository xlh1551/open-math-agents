import DiasciaComplete

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Necessary inequality if the ordinary vertex 373 were absent in the low case. -/
abbrev dmlTest (v : ChvVector) (C E : Finset ℕ) : Prop :=
  let S := crlLabels 53
  let m := Nat.log2 (chvProduct 53 v) + 1
  let g := fun s => crwH 53 v s - cypDebit true E s
  1001/1000 * dgtFixed S true true m * ctoFloor true * cypF C *
    ((∏ q ∈ E, cwlA q) * cypWeight S true 0 (cytFlags true) g) ≤ cwlBound m true * cypZ C

theorem dml_all : ∀ x ∈ diaRows true, ¬ dmlTest x.1 x.2.1 x.2.2 := by
  decide +kernel

theorem dml_excl {v : ChvVector} {C E : Finset ℕ} (row : (v,C,E) ∈ diaRows true) :
    ¬ dmlTest v C E :=
  dml_all (v,C,E) row

abbrev dmlFits (b : Bool) (v : ChvVector) (E : Finset ℕ) : Prop :=
  (∀ s ∈ crlLabels 53, cypDebit false E s ≤ crwH 53 v s) ∧
    (b = true → cypDebit false E 11 = v.1)

def dmlLow : List CytRow := [
  ((0,1,3,2,5), ∅, {67,151,157,211,607,631,3001}),
  ((0,3,3,3,2), ∅, {67,151,157,607,631,1087,1291}),
  ((0,3,3,3,2), ∅, {67,151,157,607,631,1087,1801}),
  ((0,3,3,3,2), ∅, {67,151,157,607,631,1087,1801,4027}),
  ((0,3,3,3,2), ∅, {67,151,211,271,607}),
  ((0,3,3,3,2), ∅, {67,151,211,271,631,1087}),
  ((0,3,3,3,2), ∅, {67,151,211,271,631,1087,2887}),
  ((0,3,3,3,2), ∅, {67,151,211,271,631,1087,3001}),
  ((0,3,3,3,2), ∅, {67,151,211,271,631,1087,4027}),
  ((0,3,3,3,2), ∅, {67,157,211,607,631,1087,2887}),
  ((0,3,3,3,2), ∅, {67,157,211,607,631,1087,4027}),
  ((1,1,2,4,3), ∅, {37,43,151,211,271,631}),
  ((1,2,1,2,5), ∅, {37,43,211,271,631,1087}),
  ((1,4,3,1,2), ∅, {37,43,67,151,157,607,631,1087,1801}),
  ((1,4,3,1,2), ∅, {37,43,67,151,157,607,631,1087,2311}),
  ((1,4,3,1,2), ∅, {37,43,67,151,211,271,631,1087}),
  ((2,2,3,2,2), ∅, {37,43,67,151,157,211,373,607,631})]

def dmlHigh : List CytRow := [
  ((0,1,2,2,6), ∅, {151,157,211,271,607}),
  ((0,2,2,5,2), ∅, {37,151,157,211,271,1087}),
  ((0,2,3,5,1), ∅, {67,151,271,607,631}),
  ((0,3,2,3,3), ∅, {67,271,607,631,1087}),
  ((0,3,2,3,3), ∅, {151,157,271,607,1087}),
  ((0,5,3,2,1), ∅, {37,67,151,157,211,271,1087,1291}),
  ((0,5,3,2,1), ∅, {37,67,151,157,211,271,1087,2311}),
  ((1,3,3,3,1), ∅, {37,43,67,211,271,607,1087,3001}),
  ((1,4,2,1,3), ∅, {37,43,67,271,607,631,2311}),
  ((1,4,2,1,3), ∅, {37,43,151,157,271,631,1087,2311}),
  ((1,4,3,1,2), ∅, {43,151,157,271,607,631,2311}),
  ((1,4,3,1,2), ∅, {67,151,157,211,271,373,607,1087}),
  ((2,2,3,2,2), ∅, {43,67,157,211,607,1087}),
  ((3,3,2,2,1), ∅, {43,67,151,271,607,967,1087})]

def dmlRows (b : Bool) : List CytRow := if b then dmlLow else dmlHigh

theorem dml_filter (b : Bool) :
    ∀ x ∈ diaRows b, dmlFits b x.1 x.2.2 → x ∈ dmlRows b := by
  cases b <;> decide +kernel

theorem dml_count (b : Bool) :
    (dmlRows b).length = (if b then 17 else 14) ∧
    ((dmlRows b).map Prod.fst).toFinset.card = (if b then 6 else 10) := by
  cases b <;> decide +kernel

#print axioms dml_all
#print axioms dml_excl
#print axioms dml_filter
#print axioms dml_count

end FiveSeedForest
