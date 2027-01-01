import Azalea53Higher

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k j : ℕ} {S : Finset ℕ}

theorem axj_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^(j+1) ∣ (n.factorization s).divMaxPow 2)
    (low : 1 ≤ j) :
    k ∈ axjPrimes s (padicValNat 2 (n.factorization s)) j ∧ k^(j+1) < 2^18 := by
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (acn_base D sm).2.ne'
  have nz : 0 < (n.factorization s).divMaxPow 2 := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at odd
    exact odd (dvd_zero _)
  have lower : 3 ≤ k := by
    have ne : k ≠ 2 := by
      intro eq
      have two : 2 ∣ k := by rw [eq]
      exact odd (two.trans ((dvd_pow_self k (Nat.succ_ne_zero j)).trans dv))
    have two := pr.two_le
    omega
  have powle := Nat.le_of_dvd nz dv
  have small := powle.trans_lt (ant_range D large cost at60 sm).2.2
  have upper : k < 512 := by
    by_contra! hk
    have sq : (512 : ℕ)^2 ≤ k^2 := Nat.pow_le_pow_left hk 2
    have bad := sq.trans (Nat.pow_le_pow_right pr.pos (by omega : 2 ≤ j+1))
    exact (by decide : ¬(512 : ℕ)^2 < 2^18) (bad.trans_lt small)
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lower,upper⟩,?_,pr⟩,small⟩
  have bound := (single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) sm).trans (acn_height D large cost at60)
  apply (Nat.mul_le_mul_left _ powle).trans
  rwa [mul_assoc, Nat.pow_padicValNat_mul_divMaxPow]

#print axioms axj_range

/-- Each prime power of degree at most five dividing the odd part contributes
a qualifying index, independently of which higher powers divide the odd part. -/
theorem axj_power (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^(j+1) ∣ (n.factorization s).divMaxPow 2)
    (le : j < 5) : axpPair n s (k^(j+1)) ∈ antOther n S := by
  by_cases eq : j = 0
  · subst j
    simp only [zero_add, pow_one] at dv ⊢
    exact axp_first D large cost at60 axp_test sm pr dv
  have low : 1 ≤ j := by omega
  have shape := (scl_equality D large cost).1
  obtain ⟨lo,hi,_⟩ := ant_range D large cost at60 sm
  obtain ⟨km,small⟩ := axj_range D large cost at60 sm pr dv low
  apply axp_other D shape sm pr dv
  intro p pm
  exact axj_exclude (shape ▸ sm) (mem_Ico.mpr ⟨lo,hi⟩) km (shape ▸ pm) pr small low le

#print axioms axj_power

end FiveSeedForest
