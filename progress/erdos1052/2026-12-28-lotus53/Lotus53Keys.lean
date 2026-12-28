import Lilac53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- The 36 paid keys ordered by outside price, with ties by key. -/
def lotPaid : List ℕ := [
  37,43,67,157,211,151,271,241,373,577,607,631,
  967,1291,1087,1801,2311,3001,4027,4597,2887,5323,3343,4663,
  3391,5167,7207,10111,11551,12007,13567,13903,16111,16747,21487,49927]

def lotFree : Finset ℕ := {7,31,127,8191}
def lotKeys : Finset ℕ := lotPaid.toFinset ∪ lotFree
def lotAvail (b : Bool) : Finset ℕ := lotKeys \ lvdSkip b

def lotPaidOf (b : Bool) : List ℕ :=
  if b then [
    37,43,67,157,211,151,271,373,577,607,631,1291,
    1087,1801,2311,3001,4027,2887,3391,5167,7207,10111,11551,12007,
    13567,16111,16747,21487,49927]
  else lotPaid

def lotFreeOf (b : Bool) : Finset ℕ :=
  if b then {7,127,8191} else lotFree

theorem lot_size (b : Bool) :
    (lotPaidOf b).length = (if b then 29 else 36) ∧ (lotPaidOf b).Nodup ∧
    Disjoint (lotPaidOf b).toFinset (lotFreeOf b) ∧
    (lotAvail b).card = (if b then 32 else 40) := by
  cases b <;> decide +kernel

theorem lot_split (b : Bool) :
    lotAvail b = (lotPaidOf b).toFinset ∪ lotFreeOf b := by
  cases b <;> decide +kernel

theorem lot_discounts (b : Bool) : lrwSet b ⊆ lotAvail b := by
  cases b <;> decide +kernel

theorem lot_keys : {43,373} ⊆ lotKeys := by decide +kernel

/-- Extend Frangipani's complementary list by the seven entries no longer
selected by the primary test. Its smooth sieve still covers all of them. -/
def lotOther : List ℕ := fgpOther ++ [22153,24547,32911,53503,57037,74623,184831]

theorem lot_cover {q : ℕ} (pr : q.Prime) (rem : q%6 = 1)
    (supp : (q+1).primeFactors ⊆ insert 2 (crlLabels 53))
    (paid : ∃ s ∈ crlLabels 53, s ∣ q+1) (small : q+1 ≤ 1000000)
    (miss : q ∉ lotKeys) : q ∈ lotOther := by
  by_cases hit : q ∈ fgpKeys
  · have cover : ∀ p ∈ fgpKeys, p ∈ lotKeys ∨ p ∈ lotOther := by decide +kernel
    exact (cover q hit).resolve_left miss
  exact List.mem_append.mpr (Or.inl (fgp_cover pr rem supp paid small hit))

#print axioms lot_size
#print axioms lot_split
#print axioms lot_discounts
#print axioms lot_keys
#print axioms lot_cover

end FiveSeedForest
