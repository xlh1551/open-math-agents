import Azalea53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k l i j u : ℕ} {S : Finset ℕ}

/-- Count prime factors with multiplicity in the odd part at each base. -/
noncomputable def bgnOdd (n s : ℕ) := (n.factorization s).divMaxPow 2

noncomputable def bgnMass (u : ℕ) := ∑ k ∈ u.primeFactors, u.factorization k

theorem bgn_nonzero (D : Data n S) (sm : s ∈ S) : bgnOdd n s ≠ 0 := by
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (acn_base D sm).2.ne'
  intro eq
  unfold bgnOdd at eq
  rw [eq] at odd
  exact odd (dvd_zero _)

#print axioms bgn_nonzero

/-- Distinct primes and distinct positive powers give distinct multipliers. -/
theorem bgn_inj (pk : k.Prime) (pl : l.Prime) (same : k^(i+1) = l^(j+1)) :
    k = l ∧ i = j := by
  have eq : k = l := Nat.prime_eq_prime_of_dvd_pow pk pl
    (show k ∣ l^(j+1) by rw [←same]; exact dvd_pow_self _ (Nat.succ_ne_zero _))
  subst l
  exact ⟨rfl, Nat.succ.inj (Nat.pow_right_injective pk.two_le same)⟩

#print axioms bgn_inj

/-- All prime powers through degree five count, independently at each base. -/
theorem bgn_capped (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ∑ k ∈ (bgnOdd n s).primeFactors, min 5 ((bgnOdd n s).factorization k)) ≤
      (antOther n S).card := by
  let Z := S.sigma fun s => (bgnOdd n s).primeFactors.sigma fun k =>
    range (min 5 ((bgnOdd n s).factorization k))
  have size : Z.card = ∑ s ∈ S, ∑ k ∈ (bgnOdd n s).primeFactors,
      min 5 ((bgnOdd n s).factorization k) := by
    simp only [Z,card_sigma,card_range]
  rw [←size]
  apply card_le_card_of_injOn
    (fun z : Σ _s : ℕ, Σ _k : ℕ, ℕ => axpPair n z.1 (z.2.1^(z.2.2+1)))
  · rintro ⟨s,k,j⟩ zm
    obtain ⟨sm,row⟩ := mem_sigma.mp zm
    obtain ⟨km,jm⟩ := mem_sigma.mp row
    have pr := Nat.prime_of_mem_primeFactors km
    obtain ⟨low,le⟩ := lt_min_iff.mp (mem_range.mp jm)
    exact axj_power D large cost at60 sm pr
      ((pr.pow_dvd_iff_le_factorization (bgn_nonzero D sm)).mpr le) low
  rintro ⟨s,k,i⟩ zm ⟨t,l,j⟩ wm same
  have first : (⟨s,k^(i+1)⟩ : Σ _s : ℕ, ℕ) = ⟨t,l^(j+1)⟩ :=
    atb_inj n same
  have eq : s = t := congrArg Sigma.fst first
  subst t
  have pk := Nat.prime_of_mem_primeFactors (mem_sigma.mp (mem_sigma.mp zm).2).1
  have pl := Nat.prime_of_mem_primeFactors (mem_sigma.mp (mem_sigma.mp wm).2).1
  have pw : k^(i+1) = l^(j+1) := congrArg (fun z : Σ _s : ℕ, ℕ => z.2) first
  obtain ⟨rfl,rfl⟩ := bgn_inj pk pl pw
  rfl

#print axioms bgn_capped

/-- With four or fewer places, the cap of five is never attained.
This removes the cap from every summand. -/
theorem bgn_mass (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (few : (antOther n S).card ≤ 4) :
    (∑ s ∈ S, bgnMass (bgnOdd n s)) ≤ (antOther n S).card := by
  have paid := bgn_capped D large cost at60
  let f := fun s k => min 5 ((bgnOdd n s).factorization k)
  let g := fun s => ∑ k ∈ (bgnOdd n s).primeFactors, f s k
  have small : (∑ s ∈ S, g s) ≤ 4 := paid.trans few
  apply le_trans _ paid
  apply sum_le_sum
  intro s sm
  have low : g s ≤ 4 :=
    (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) sm).trans small
  unfold bgnMass
  apply sum_le_sum
  intro k km
  have cap : f s k ≤ 4 :=
    (single_le_sum (f := f s) (fun _ _ => Nat.zero_le _) km).trans low
  dsimp only [f] at cap
  omega

#print axioms bgn_mass

end FiveSeedForest
