import CyclamenResidual

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cym_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10) : False := by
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
  have size : oddCost (crlLabels t) T = 10 := by rw [←shape]; exact cost
  obtain ⟨mem, _, _⟩ := cfv_expand ht T size
  obtain ⟨ini, C, sub, no31, out, test⟩ := cyp_tests D large cost ha hb ht shape
  have fin : cymFinal t a b (chvVector T t)
      (cypKeys n S a ∩ (cymBlocks t a).foldl (· ∪ ·) cwlFlags) := by
    by_contra miss
    exact cym_check ht a b valid (chvVector T t) mem (cym_valid ini sub no31 out test miss)
  obtain ⟨ht53, onA, onB, rows⟩ := fin
  rw [ht53, onA, cym_flags] at rows
  rw [ht53] at shape
  rw [onA] at ha
  rw [onB] at hb
  rcases rows with ⟨hv, he⟩ | ⟨hv, he⟩
  · exact cyp_low_one D large cost ha hb shape hv he
  exact cyp_low_two D large cost ha hb shape hv he

theorem cym_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    11 ≤ oddCost S (sourceForest n S 2) := by
  have lower := crw_complete D large
  by_contra! bad
  exact cym_exclude D large (by omega)

#print axioms cym_exclude
#print axioms cym_complete

end FiveSeedForest
