import ComfreyChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cmv_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 7) : False := by
  let T := sourceForest n S 2
  let k := oddCost S T
  have hk : k = 6 ∨ k = 7 := by
    have lo := cle_complete D large
    unfold k T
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
  have size : oddCost (crlLabels t) T = k := by rw [←shape]
  obtain ⟨mem, prod, weight⟩ := cmv_expand ht T size
  rw [←shape] at prod weight
  change chvProduct t v = M at prod
  change cmvWeight t v = ∏ s ∈ S, cmzFactor s (charge T s) at weight
  have index : m = Nat.log2 M + 1 := chv_index D
  apply cmv_check ht hk a v mem
  dsimp only [cmvValid]
  rw [prod, weight, ←index]
  exact ⟨chv_lower D, cmz_complete D large cost ha⟩

theorem cmv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    8 ≤ oddCost S (sourceForest n S 2) := by
  by_contra! bad
  exact cmv_exclude D large (by omega)

#print axioms cmv_exclude
#print axioms cmv_complete

end FiveSeedForest
