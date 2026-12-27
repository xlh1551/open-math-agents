import CornflowerChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cfv_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8) : False := by
  let T := sourceForest n S 2
  have size8 : oddCost S T = 8 := by
    have lo := cmv_complete D large
    unfold T
    omega
  let M := aubOdd S T
  let m := padicValNat 2 n + 1 - charge T 2
  let a := decide (n.factorization 11 = 2)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  let v := chvVector T t
  have size : oddCost (crlLabels t) T = 8 := by rw [←shape]; exact size8
  obtain ⟨mem, prod, weight⟩ := cfv_expand ht T size
  rw [←shape] at prod weight
  change chvProduct t v = M at prod
  change cfvWeight t v = ∏ s ∈ S, cfzFactor s (charge T s) at weight
  have index : m = Nat.log2 M + 1 := chv_index D
  apply cfv_check ht a v mem
  dsimp only [cfvValid]
  rw [prod, weight, ←index, ←shape]
  exact ⟨chv_lower D, cfz_complete D large cost ha⟩

theorem cfv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    9 ≤ oddCost S (sourceForest n S 2) := by
  by_contra! bad
  exact cfv_exclude D large (by omega)

#print axioms cfv_exclude
#print axioms cfv_complete

end FiveSeedForest
