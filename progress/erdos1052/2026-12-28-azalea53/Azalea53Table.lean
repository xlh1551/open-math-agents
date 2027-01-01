import Astrantia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- At each base and dyadic level, the weighted height bounds the particular
prime power under test. -/
def axjPrimes (s t j : ℕ) : Finset ℕ :=
  (Ico 3 512).filter fun k =>
    acnWeight s * 2^t * k^(j+1) ≤ 511705088 * 1024 ∧ k.Prime

def axjTable (j : ℕ) : Prop :=
  ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28,
    ∀ k ∈ axjPrimes s t j, ∀ p ∈ crlLabels 53,
      let x := angResidue s (p^7) t
      (axpPow x (p^7) 18 (k^(j+1)) + axpPow x (p^7) 18 (k^j) + 2) % (p^7) ≠ 0

theorem axj_square : axjTable 1 := by
  unfold axjTable
  intro s sm
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms axj_square

end FiveSeedForest
