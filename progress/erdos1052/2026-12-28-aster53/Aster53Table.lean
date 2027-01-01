import Aster53Rows

open Finset
open scoped Nat BigOperators Classical

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Check the six lifts starting at the odd-part period modulo p.
At p = s the residue of x is zero, so the constant 2 excludes all
positive exponents. -/
theorem axp_table : ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28,
    ∀ p ∈ crlLabels 53,
      let x := angResidue s (p^7) t
      if s = p then x % p = 0 ∧ 2 % p ≠ 0
      else axpRows x p 7 = [] ∧
        ∀ i ∈ Icc 0 7, 0 < axpPeriod p i ∧ axpPeriod p i < 2^64 ∧
          axpPow x (p^i) 64 (axpPeriod p i) = 1 % (p^i) := by
  -- Keep the kernel's reduction cache local to each base.
  intro s sm
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms axp_table

end FiveSeedForest
