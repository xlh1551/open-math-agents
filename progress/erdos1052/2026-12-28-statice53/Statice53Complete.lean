import Statice53Run

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

theorem stx_exclude75 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    chvVector (sourceForest n S 2) 53 ≠ sldxExcept := by
  intro same
  obtain ⟨A, listed, dis⟩ := stx_pick D large cost ne same stx_unique75
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  have ok := Eq.mpr (congrArg (fun v => stxReady false (v,sgoHigh75)) same) stx_ready75
  have test := (congrArg (fun v => stxCheck paePlain 1 false v sgoHigh75) same).trans stx_test75
  exact stx_reject (b := false) (A := A) (M := sgoHigh75) (more := paePlain) (f := 1)
    D large cost ha listed dis ok pae_plain test

def stxLast : List (ChvVector × ℕ) :=
  [((3,3,2,3,2),61), ((3,3,3,3,1),59), ((3,3,4,1,2),58)]

theorem stx_remaining : ∀ t ∈ sprxPairs, 2 ≤ t.1.2.1 → t.1 ≠ sldxExcept →
    t.1.2.1 = 3 ∧ t.2 ≤ 61 ∧ t ∈ stxLast := by
  decide +kernel

theorem stx_last (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    let T := sourceForest n S 2
    charge T 17 = 3 ∧ kdnM n S ≤ 61 ∧ (chvVector T 53,kdnM n S) ∈ stxLast := by
  have branch := (sldx_three D large cost three).1
  have ne : n.factorization 11 ≠ 2 := fun e => (by decide : ¬4 ∣ 2) (e ▸ branch)
  exact stx_remaining _ (sprx_three D large cost three).1 (stx_first D large cost three).1
    (stx_exclude75 D large cost ne)

/-- If the charge at 11 reaches three, the charge at 17 is also three. -/
theorem stx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    charge (sourceForest n S 2) 17 = 3 :=
  (stx_last D large cost three).1

#print axioms stx_exclude75
#print axioms stx_remaining
#print axioms stx_last
#print axioms stx_complete

end FiveSeedForest
