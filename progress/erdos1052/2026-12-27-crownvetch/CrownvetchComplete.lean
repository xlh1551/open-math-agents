import CrownvetchChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem crw_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9) : False := by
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
  have size : oddCost (crlLabels t) T = 9 := by rw [←shape]; exact cost
  obtain ⟨mem, prod, _⟩ := cfv_expand ht T size
  have eq := crw_equal ht T
  rw [←shape] at prod eq
  obtain ⟨E, sub, test⟩ := crc_complete D large cost ha hb
  have transferred := crw_congr (fun s sm => (eq s sm).symm) test
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  apply crw_check ht a b valid (chvVector T t) mem
  dsimp only [crwValid]
  rw [prod, ←index, ←shape]
  exact ⟨chv_lower D, transferred.1, E, mem_powerset.mpr sub, transferred⟩

theorem crw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    10 ≤ oddCost S (sourceForest n S 2) := by
  have lower := cfv_complete D large
  by_contra! bad
  exact crw_exclude D large (by omega)

#print axioms crw_exclude
#print axioms crw_complete

end FiveSeedForest
