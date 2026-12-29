import Verbena53Classification

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p k : ℕ} {S : Finset ℕ} {b : Bool}

/-- The i-th positive power must have rank at least i. -/
theorem vrb_length (pmin : 31 ≤ p) (kp : 0 < k) (eq : p^k = padicValNat 2 n)
    (ready : ∀ t : ℕ, t ∣ padicValNat 2 n → t ≠ 1 → valReady b (valState n S t))
    (step : ∀ t u : ℕ, u ∣ padicValNat 2 n → 3 ≤ t → t < u → t ∣ u →
      valState n S t < valState n S u) : k ≤ vrbHeight b := by
  have divides (i : ℕ) (ik : i ≤ k) : p^i ∣ padicValNat 2 n := by
    rw [←eq]
    exact pow_dvd_pow _ ik
  have big (i : ℕ) (ip : 0 < i) : 3 ≤ p^i := by
    have bound := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ i by omega)
    rw [pow_one] at bound
    omega
  have mem (i : ℕ) (ip : 0 < i) (ik : i ≤ k) : valState n S (p^i) ∈ vrbAllowed b :=
    vrb_member (ready _ (divides i ik) (by have := big i ip; omega))
  have rank (i : ℕ) (ip : 0 < i) (ik : i ≤ k) : i ≤ vrbRank b (valState n S (p^i)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have next := mem (i+1) ip ik
      by_cases first : i = 0
      · have init := (vrb_rank b _ next).1
        omega
      have pos : 0 < i := by omega
      have small := step _ _ (divides _ ik) (big i pos)
        (Nat.pow_lt_pow_right (by omega : 1 < p) (Nat.lt_succ_self i))
        (pow_dvd_pow _ (Nat.le_succ i))
      have lt := (vrb_rank b _ (mem i pos (by omega))).2.2 _ next small
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih pos (by omega)) lt)
  exact (rank k kp le_rfl).trans (vrb_rank b _ (mem k kp le_rfl)).2.1

/-- At index sixty, the binary exponent is a prime, a prime square
or a prime cube. The cube requires the optional key 13567. -/
theorem vrb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ∃ p k : ℕ, p.Prime ∧ 31 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ k ≤ 3 ∧
      (k = 3 → 13567 ∈ lotChosen n S) ∧ p^k = padicValNat 2 n := by
  obtain ⟨p, k, pr, low, res, pos, eq⟩ := (vac_complete D large cost at60).2
  obtain ⟨b, sel, ready, step⟩ := val_complete D large cost at60
  have bound := vrb_length low pos eq ready step
  refine ⟨p, k, pr, low, res, pos, bound.trans ?_, ?_, eq⟩
  · cases b <;> decide
  intro cube
  rw [sel]
  cases b
  · change k ≤ 2 at bound
    omega
  exact mem_insert_self _ _

#print axioms vrb_length
#print axioms vrb_complete

end FiveSeedForest
