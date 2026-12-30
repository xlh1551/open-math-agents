import Wisteria53Row02

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem wst_table : ∀ r ∈ vsaRows, wcrTest r = true := by
  intro r rm
  simp only [vsaRows, List.mem_cons, List.not_mem_nil, or_false] at rm
  rcases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wst_r01
  · exact wst_r02
  · exact wst_r03
  · exact wst_r04
  · exact wst_r05
  · exact wst_r06
  · exact wst_r07
  · exact wst_r08
  · exact wst_r09
  · exact wst_r10
  · exact wcr_example.1
  · exact wst_r12
  · exact wst_r13
  · exact wst_r14
  · exact wst_r15
  · exact wst_r16
  · exact wst_r17

theorem wst_exclude (D : Data n S) : ∀ r ∈ vsaRows, ¬vsaLive n S r :=
  fun r rm => wcr_complete D rm (wst_table r rm)

/-- At binary odd cost thirteen and index sixty the binary exponent
is prime, at least 163 and congruent to one modulo six. -/
theorem wst_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (padicValNat 2 n).Prime ∧ 163 ≤ padicValNat 2 n ∧ padicValNat 2 n % 6 = 1 :=
  vsa_prime D large cost at60 (wst_exclude D)

theorem wst_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (bad : ¬((padicValNat 2 n).Prime ∧ 163 ≤ padicValNat 2 n ∧ padicValNat 2 n % 6 = 1)) :
    61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  by_contra! upper
  exact bad (wst_complete D large cost (by omega))

#print axioms wst_table
#print axioms wst_exclude
#print axioms wst_complete
#print axioms wst_raise

end FiveSeedForest
