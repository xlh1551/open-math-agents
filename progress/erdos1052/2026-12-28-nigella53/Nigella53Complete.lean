import Nigella53Run

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 600

variable {b : Bool} {n : ℕ} {S : Finset ℕ}

/-- One group works for every choice of continuation. -/
theorem ngl_groups (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    let O := kdnOutside n S b
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∀ finish : NglFinish,
      nglCheck finish b h M = true → nglReached finish b h 22000 O := by
  intro h O
  obtain ⟨M, hit, A, pick, table, ok, _⟩ := nmx_root D large shape cost ha
  exact ⟨M, hit, fun finish test => ngl_start (finish := finish) pick table ok test⟩

def nglEmpty : NglFinish := fun _ _ _ _ => false

theorem ngl_impossible {h : ChvVector} {O : Finset ℕ} :
    ¬ nglReached nglEmpty b h 22000 O := by
  rintro ⟨_, _, _, _, _, _, _, bad⟩
  exact Bool.false_ne_true bad

theorem ngl_one : ∀ z ∈ mmxLowGroups, z.1 = (0,2,2,4,4) →
    nglCheck nglEmpty true z.1 z.2 = true := by
  decide +kernel

theorem ngl_three : ∀ z ∈ mmxLowGroups, z.1 = (0,2,5,2,3) →
    nglCheck nglEmpty true z.1 z.2 = true := by
  decide +kernel

/-- Two low vectors are impossible already at the prefix stage. -/
theorem ngl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (low : n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    h ≠ (0,2,2,4,4) ∧ h ≠ (0,2,5,2,3) := by
  intro h
  obtain ⟨M, hit, reach⟩ := ngl_groups (b := true) D large shape cost (by simp [low])
  exact ⟨fun eq => ngl_impossible (reach nglEmpty (ngl_one (h,M) hit eq)),
    fun eq => ngl_impossible (reach nglEmpty (ngl_three (h,M) hit eq))⟩

#print axioms ngl_groups
#print axioms ngl_impossible
#print axioms ngl_one
#print axioms ngl_three
#print axioms ngl_complete

end FiveSeedForest
