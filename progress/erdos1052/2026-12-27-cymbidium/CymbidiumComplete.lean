import CymbidiumChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cymb_eleven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) :
    S = crlLabels 53 ∧ (n.factorization 11 = 2 ∨ 4 ∣ n.factorization 11) := by
  let T := sourceForest n S 2
  let a := decide (n.factorization 11 = 2)
  let b := decide (¬4 ∣ n.factorization 11)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have hb : b = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  have valid (on : a = true) : b = true := hb.mpr (by rw [ha.mp on]; decide)
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  have size : oddCost (crlLabels t) T = 11 := by rw [←shape]; exact cost
  obtain ⟨mem, _, _⟩ := cfv_expand ht T size
  obtain ⟨ini, C, sub, no31, out, test⟩ := cypd_tests D large ha hb ht shape
  have same : a = b := by
    by_contra ne
    have classify : ∀ u w : Bool, (u = true → w = true) → u ≠ w →
        u = false ∧ w = true := by decide
    have ab := classify a b valid ne
    rw [ab.1, ab.2] at ini
    exact cymb_middle ht (chvVector T t) mem ini
  have support : S = crlLabels 53 := by
    rcases ht with h|h
    · have ok := cymb_valid ini sub no31 out test
      rw [h, ←same] at ok
      rw [h] at mem
      exact (cymb_heavy a _ mem ok).elim
    exact shape.trans (congrArg crlLabels h)
  refine ⟨support, ?_⟩
  by_cases on : a = true
  · exact Or.inl (ha.mp on)
  exact Or.inr (Classical.byContradiction fun off => on (same.trans (hb.mpr off)))

theorem cymb_forty_one (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) : 12 ≤ oddCost S (sourceForest n S 2) := by
  have lower := cym_complete D large
  by_contra! bad
  have eq := (cymb_eleven D large (by omega)).1
  exact (by decide : crlLabels 41 ≠ crlLabels 53) (shape.symm.trans eq)

theorem cymb_not_two (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11) :
    12 ≤ oddCost S (sourceForest n S 2) := by
  have lower := cym_complete D large
  by_contra! bad
  exact miss ((cymb_eleven D large (by omega)).2.resolve_left ne)

#print axioms cymb_eleven
#print axioms cymb_forty_one
#print axioms cymb_not_two

end FiveSeedForest
