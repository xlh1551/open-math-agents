import Aster53Prime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k : ℕ} {S : Finset ℕ}

/-- The remaining finite arithmetic for all first powers. -/
def axpTest : Prop :=
  ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28, ∀ p ∈ crlLabels 53,
    ∀ k : ℕ, 0 < k → k < 2^18 → ¬p^7 ∣ (s^(2^t))^k + s^(2^t) + 2

theorem axp_first (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : axpTest) (sm : s ∈ S) (pr : k.Prime)
    (dv : k ∣ (n.factorization s).divMaxPow 2) :
    axpPair n s k ∈ antOther n S := by
  have shape := (scl_equality D large cost).1
  obtain ⟨lo,hi,cap⟩ := ant_range D large cost at60 sm
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (acn_base D sm).2.ne'
  have pos : 0 < (n.factorization s).divMaxPow 2 := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at odd
    exact odd (dvd_zero _)
  have hit : k^(0+1) ∣ (n.factorization s).divMaxPow 2 := by simpa using dv
  have extra := axp_other D shape sm pr hit (by
    intro p pm
    simpa only [pow_zero,pow_one,zero_add] using
      test s (shape ▸ sm) _ (mem_Ico.mpr ⟨lo,hi⟩) p (shape ▸ pm) k pr.pos
        ((Nat.le_of_dvd pos dv).trans_lt cap))
  simpa only [zero_add,pow_one] using extra

#print axioms axp_first

/-- Either some odd part supplies a first-power index, or the
divisor sum is exactly five. -/
theorem axp_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : axpTest) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 14 := by
  by_cases some : ∃ s ∈ S, (n.factorization s).divMaxPow 2 ≠ 1
  · obtain ⟨s,sm,ne⟩ := some
    obtain ⟨k,pr,dv⟩ := Nat.exists_prime_and_dvd ne
    exact ant_one D large cost at60 ⟨_,axp_first D large cost at60 test sm pr dv⟩
  have one (s : ℕ) (sm : s ∈ S) : ((n.factorization s).divMaxPow 2).divisors.card = 1 := by
    have eq : (n.factorization s).divMaxPow 2 = 1 :=
      Classical.byContradiction fun ne => some ⟨s,sm,ne⟩
    rw [eq,Nat.divisors_one,card_singleton]
  rw [sum_const_nat one, (scl_equality D large cost).1]
  decide

#print axioms axp_bound

end FiveSeedForest
