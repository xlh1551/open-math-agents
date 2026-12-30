import Angelica53Residues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s a t F q : ℕ} {S : Finset ℕ}

/-- Each base contributes the first cyclotomic index at its own
dyadic level, regardless of the odd part of its exponent. -/
noncomputable def angDyad (n s : ℕ) : Σ _s : ℕ, ℕ :=
  ⟨s, 2^(padicValNat 2 (n.factorization s)+1)⟩

theorem ang_levels (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ angBases) :
    12 ≤ padicValNat 2 (n.factorization s) ∧ padicValNat 2 (n.factorization s) < 28 := by
  obtain ⟨member, _, _, level, weight⟩ := ang_bases s sm
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  have base : s ∈ S := shape.symm ▸ member
  have pos := (acn_base D base).2
  have dv := yrr_level D large shape four base
  refine ⟨level.trans ((padicValNat_dvd_iff_le pos.ne').mp dv), ?_⟩
  by_contra! high
  have wide := Nat.le_of_dvd pos ((padicValNat_dvd_iff_le pos.ne').mpr high)
  have bound := single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) base
  exact (by decide : ¬3542 * 2^28 ≤ 511705088*1024)
    ((Nat.mul_le_mul weight wide).trans (bound.trans (acn_height D large cost at60)))

#print axioms ang_levels

theorem ang_index (pos : 0 < a) :
    2^(padicValNat 2 a + 1) ∈ acnIndices a := by
  have dv : 2^(padicValNat 2 a) ∣ a := (padicValNat_dvd_iff_le pos.ne').mpr le_rfl
  apply mem_sdiff.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩
  · rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ dv
  intro m
  have bad : padicValNat 2 a + 1 ≤ padicValNat 2 a :=
    (padicValNat_dvd_iff_le pos.ne').mp (Nat.dvd_of_mem_divisors m)
  omega

#print axioms ang_index

/-- At a pure power of two the index set is a singleton. -/
theorem ang_value (hs : 1 < s) (t : ℕ) : acnValue s (2^(t+1)) = s^(2^t)+1 := by
  have pos : 0 < (2:ℕ)^t := by positivity
  have member : 2^(t+1) ∈ acnIndices (2^t) := by
    apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩
    · exact ⟨1, by rw [pow_succ', mul_one]⟩
    intro m
    have bad := Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors m)
    rw [pow_succ'] at bad
    omega
  have count := acn_card pos
  rw [Nat.divMaxPow_base_pow Nat.zero_lt_two.ne', Nat.divisors_one, card_singleton] at count
  have one : ({2^(t+1)} : Finset ℕ) = acnIndices (2^t) :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr member) (by rw [count, card_singleton])
  have product := acn_product hs pos
  rw [←one, prod_singleton] at product
  exact product

#print axioms ang_value

theorem ang_dyad (D : Data n S) (shape : S = crlLabels 53) (sm : s ∈ angBases) :
    angDyad n s ∈ acnPairs n S ∧
      acnFactor (angDyad n s) = s^(2^(padicValNat 2 (n.factorization s)))+1 := by
  have base : s ∈ S := shape.symm ▸ (ang_bases s sm).1
  obtain ⟨low,pos⟩ := acn_base D base
  exact ⟨mem_sigma.mpr ⟨base, ang_index pos⟩, ang_value (by omega : 1 < s) _⟩

#print axioms ang_dyad

/-- In a squarefree even factor with exactly one odd prime divisor,
that divisor is the entire odd part. -/
theorem ang_single (sq : Squarefree F) (even : 2 ∣ F) (pr : q.Prime) (ne : q ≠ 2)
    (hit : q ∣ F) (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ F → r = q) :
    F = 2*q := by
  have factors : F.primeFactors = {2,q} := by
    ext r
    rw [Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · intro m
      by_cases two : r = 2
      · exact Or.inl two
      exact Or.inr (only r m.1 two m.2.1)
    rintro (two|same)
    · subst r
      exact ⟨Nat.prime_two,even,sq.ne_zero⟩
    subst r
    exact ⟨pr,hit,sq.ne_zero⟩
  have prod := Nat.prod_primeFactors_of_squarefree sq
  rw [factors, prod_insert (by simpa using ne.symm), prod_singleton] at prod
  exact prod.symm

#print axioms ang_single

end FiveSeedForest
