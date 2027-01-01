import Astilbe53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k j : ℕ} {S : Finset ℕ}

theorem atb_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^3 ∣ (n.factorization s).divMaxPow 2) :
    k ∈ atbPrimes s (padicValNat 2 (n.factorization s)) := by
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (acn_base D sm).2.ne'
  have nz : 0 < (n.factorization s).divMaxPow 2 := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at odd
    exact odd (dvd_zero _)
  have low : 3 ≤ k := by
    have ne : k ≠ 2 := by
      intro eq
      have two : 2 ∣ k := by rw [eq]
      exact odd (two.trans ((dvd_pow_self k (by decide : 3 ≠ 0)).trans dv))
    have two := pr.two_le
    omega
  have cube := Nat.le_of_dvd nz dv
  have high : k < 64 := by
    by_contra! largeK
    have bad := (Nat.pow_le_pow_left largeK 3).trans cube
    exact (by decide : ¬(64:ℕ)^3 < 2^18)
      (bad.trans_lt (ant_range D large cost at60 sm).2.2)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨low,high⟩,pr,?_⟩
  have bound := (single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) sm).trans (acn_height D large cost at60)
  apply (Nat.mul_le_mul_left _ cube).trans
  rwa [mul_assoc, Nat.pow_padicValNat_mul_divMaxPow]

#print axioms atb_range

/-- If a cube divides the odd part, both its square and its cube
give additional qualifying indices. -/
theorem atb_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^3 ∣ (n.factorization s).divMaxPow 2)
    (jm : j ∈ Ico 1 3) : axpPair n s (k^(j+1)) ∈ antOther n S := by
  have shape := (scl_equality D large cost).1
  obtain ⟨lo,hi,_⟩ := ant_range D large cost at60 sm
  have km := atb_range D large cost at60 sm pr dv
  have sub : k^(j+1) ∣ (n.factorization s).divMaxPow 2 :=
    (pow_dvd_pow k (mem_Ico.mp jm).2).trans dv
  apply axp_other D shape sm pr sub
  intro p pm
  exact atb_exclude (shape ▸ sm) (mem_Ico.mpr ⟨lo,hi⟩) km (shape ▸ pm) jm

#print axioms atb_extra

theorem atb_three (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^3 ∣ (n.factorization s).divMaxPow 2) :
    3 ≤ (antOther n S).card := by
  have first := axp_first D large cost at60 axp_test sm pr
    ((dvd_pow_self k (by decide : 3 ≠ 0)).trans dv)
  have second : axpPair n s (k^2) ∈ antOther n S :=
    atb_extra D large cost at60 sm pr dv (by decide : 1 ∈ Ico 1 3)
  have third : axpPair n s (k^3) ∈ antOther n S :=
    atb_extra D large cost at60 sm pr dv (by decide : 2 ∈ Ico 1 3)
  have sub : ({axpPair n s k, axpPair n s (k^2), axpPair n s (k^3)} :
      Finset (Σ _s : ℕ, ℕ)) ⊆ antOther n S :=
    insert_subset first (insert_subset second (singleton_subset_iff.mpr third))
  have inj : Function.Injective (axpPair n s) := by
    intro a b eq
    have same : (⟨s,a⟩ : Σ _s : ℕ, ℕ) = ⟨s,b⟩ := by
      apply atb_inj n
      exact eq
    exact congrArg (fun z : Σ _s : ℕ, ℕ => z.2) same
  have h₁ : k < k^2 := by
    simpa using (Nat.pow_lt_pow_right pr.one_lt (by decide : 1 < 2))
  have h₂ : k^2 < k^3 := Nat.pow_lt_pow_right pr.one_lt (by decide)
  have bound := card_le_card sub
  rw [card_triple_eq_three_iff.mpr ⟨inj.ne h₁.ne,inj.ne (h₁.trans h₂).ne,inj.ne h₂.ne⟩] at bound
  exact bound

#print axioms atb_three

end FiveSeedForest
