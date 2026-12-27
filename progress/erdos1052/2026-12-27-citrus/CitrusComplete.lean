import CitrusChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cle_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    oddCost S (sourceForest n S 2) ≠ 5 := by
  intro cost
  let T := sourceForest n S 2
  let M := aubOdd S T
  let m := padicValNat 2 n + 1 - charge T 2
  let a := decide (¬4 ∣ n.factorization 11)
  have ha : a = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  let v := chvVector T t
  have five : oddCost (crlLabels t) T = 5 := by rw [←shape]; exact cost
  obtain ⟨mem, prod, weight⟩ := cle_expand ht T five
  rw [←shape] at prod weight
  change chvProduct t v = M at prod
  change cleWeight t v = ∏ s ∈ S, clkFactor s (charge T s) at weight
  have index : m = Nat.log2 M + 1 := chv_index D
  apply cle_check ht a v mem
  dsimp only [cleValid]
  rw [prod, weight, ←index, ←shape]
  exact ⟨chv_lower D, clk_complete D large cost ha⟩

theorem cle_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    6 ≤ oddCost S (sourceForest n S 2) := by
  have prior := chi_complete D large
  have stricter := cle_exclude D large
  omega

#print axioms cle_exclude
#print axioms cle_complete

end FiveSeedForest
