import Bellflower53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- For p different from the base, test the final list of representatives.
Keep a separate kernel decision for each base. -/
def bflTable (s : ℕ) : Prop :=
  ∀ t ∈ Ico (yrrLevel s) 28, ∀ k ∈ bflPrimes s t, ∀ p ∈ (crlLabels 53).erase s,
    let x := angResidue s (p^7) t
    let y := axpPow x (p^7) 6 k
    bflRows x y p (bflCap s t k) 5 = []

theorem bfl_table11 : bflTable 11 := by
  unfold bflTable
  decide +kernel

#print axioms bfl_table11

theorem bfl_table17 : bflTable 17 := by
  unfold bflTable
  decide +kernel

#print axioms bfl_table17

theorem bfl_table19 : bflTable 19 := by
  unfold bflTable
  decide +kernel

#print axioms bfl_table19

theorem bfl_table53 : bflTable 53 := by
  unfold bflTable
  decide +kernel

#print axioms bfl_table53

theorem bfl_table79 : bflTable 79 := by
  unfold bflTable
  decide +kernel

#print axioms bfl_table79

theorem bfl_table {s : ℕ} (sm : s ∈ crlLabels 53) : bflTable s := by
  simp only [crlLabels,mem_insert,mem_singleton] at sm
  rcases sm with rfl|rfl|rfl|rfl|rfl
  · exact bfl_table11
  · exact bfl_table17
  · exact bfl_table19
  · exact bfl_table53
  · exact bfl_table79

#print axioms bfl_table

end FiveSeedForest
