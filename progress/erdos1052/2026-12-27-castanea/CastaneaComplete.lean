import CastaneaLarge

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cst_high (D : Data n S) :
    ∀ s ∈ (S.erase 11).erase 17, 256 ∣ n.factorization s := by
  intro s h
  obtain ⟨ne17, h⟩ := mem_erase.mp h
  obtain ⟨ne11, sm⟩ := mem_erase.mp h
  have cases : s = 19 ∨ s = 41 ∨ s = 53 ∨ s = 79 := by
    rcases D.shape with e|e <;> rw [e] at sm <;>
      simp only [mem_insert, mem_singleton] at sm <;> omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact cst_19 D sm
  · exact cst_41 D sm
  · exact cst_53 D sm
  exact cst_79 D sm

-- The obstruction involving 13 is adapted from FiveNoFiveConditional.
-- Retain the forced prime in the complementary product when 13 is absent.
theorem cst_exception (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    4 ∣ n.factorization 17 ∧ ¬8 ∣ n.factorization 17 ∧
      41761 ∈ crdOutside n S ∧ ¬13 ∣ n := by
  have sm : 17 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have first := crd_cover D sm
  have four : 4 ∣ n.factorization 17 :=
    cst_lift (cst_even D sm) (by decide : 5 ∣ 17^2+1)
      (cne_avoid D first (by decide) (by decide))
  have bad : ¬8 ∣ n.factorization 17 := by
    intro h8
    apply csp_exclude D large _ cost
    intro s h
    by_cases eq : s = 17
    · subst s
      exact cst_17 D sm h8
    exact cst_high D s (mem_erase.mpr ⟨eq, h⟩)
  have hit : 41761 ∣ crdPower n 17+1 := by
    by_contra no
    exact bad (cst_lift four (by decide : 41761 ∣ 17^4+1) no)
  have pr : Nat.Prime 41761 := by norm_num
  have pm := (cne_jump D first pr (by decide) hit).1
  refine ⟨four, bad, pm, ?_⟩
  intro th
  exact fork_blocked D pr (by decide) (by decide)
    (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp pm).1)
    (by norm_num : Nat.Prime 13) (by decide) (by decide) th (by decide)
    (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)

theorem cst_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) (h13 : 13 ∣ n) :
    4 ≤ oddCost S (sourceForest n S 2) := by
  have prior : 3 ≤ oddCost S (sourceForest n S 2) := (avn_complete D large).1
  by_contra! low
  exact (cst_exception D large (by omega)).2.2.2 h13

#print axioms cst_high
#print axioms cst_exception
#print axioms cst_complete

end FiveSeedForest
