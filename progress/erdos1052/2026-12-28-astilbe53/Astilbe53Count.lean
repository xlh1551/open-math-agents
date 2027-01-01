import Aster53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s u : ℕ} {S : Finset ℕ}

/-- The odd multipliers can be recovered even when the starting
dyadic level varies with the base. -/
theorem atb_inj (n : ℕ) :
    Function.Injective (fun z : Σ _s : ℕ, ℕ => axpPair n z.1 z.2) := by
  rintro ⟨s,k⟩ ⟨t,l⟩ same
  have eq : s = t := congrArg Sigma.fst same
  subst t
  have second : 2^(padicValNat 2 (n.factorization s)+1)*k =
      2^(padicValNat 2 (n.factorization s)+1)*l :=
    congrArg (fun z : Σ _s : ℕ, ℕ => z.2) same
  have eq := Nat.eq_of_mul_eq_mul_left (by positivity) second
  subst l
  rfl

#print axioms atb_inj

/-- Count distinct prime divisors separately at each of the five bases. -/
theorem atb_distinct (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).primeFactors.card) ≤
      (antOther n S).card := by
  let Z := S.sigma fun s => ((n.factorization s).divMaxPow 2).primeFactors
  have eq : Z.card = ∑ s ∈ S, ((n.factorization s).divMaxPow 2).primeFactors.card :=
    card_sigma _ _
  rw [←eq]
  refine card_le_card_of_injOn (fun z : Σ _s : ℕ, ℕ => axpPair n z.1 z.2) ?_ (atb_inj n).injOn
  intro z zm
  obtain ⟨sm,km⟩ := mem_sigma.mp zm
  exact axp_first D large cost at60 axp_test sm (Nat.prime_of_mem_primeFactors km)
    (Nat.dvd_of_mem_primeFactors km)

#print axioms atb_distinct

/-- With at most two distinct primes and no cube divisor, the
divisor count is at most 1, 3 or 9 according to the number of primes. -/
theorem atb_divisors (nz : u ≠ 0) (few : u.primeFactors.card ≤ 2)
    (miss : ∀ k ∈ u.primeFactors, ¬k^3 ∣ u) :
    u.divisors.card ≤ 1 + 4*u.primeFactors.card := by
  calc
    _ = ∏ k ∈ u.primeFactors, (u.factorization k + 1) := Nat.card_divisors nz
    _ ≤ ∏ _k ∈ u.primeFactors, 3 := by
      apply prod_le_prod'
      intro k km
      have pr := Nat.prime_of_mem_primeFactors km
      have low : ¬3 ≤ u.factorization k :=
        fun h => miss k km ((pr.pow_dvd_iff_le_factorization nz).mpr h)
      omega
    _ = 3^u.primeFactors.card := prod_const _
    _ ≤ 1+4*u.primeFactors.card := by interval_cases u.primeFactors.card <;> decide

#print axioms atb_divisors

/-- A sum of at least fourteen leaves room for at most two prime
indices. If there is no cube, their total contribution is at most eight
beyond the five initial divisors. -/
theorem atb_cube (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) :
    ∃ s ∈ S, ∃ k : ℕ, k.Prime ∧ k^3 ∣ (n.factorization s).divMaxPow 2 := by
  let r := fun s => ((n.factorization s).divMaxPow 2).primeFactors.card
  have few : ∑ s ∈ S, r s ≤ 2 := by
    apply (atb_distinct D large cost at60).trans
    have count := ant_count D large cost at60 many
    omega
  by_contra! miss
  have bound (s : ℕ) (sm : s ∈ S) :
      ((n.factorization s).divMaxPow 2).divisors.card ≤ 1 + 4*r s := by
    have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (acn_base D sm).2.ne'
    have nz : (n.factorization s).divMaxPow 2 ≠ 0 := by
      intro eq
      rw [eq] at odd
      exact odd (dvd_zero _)
    have low := (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) sm).trans few
    exact atb_divisors nz low fun k km => miss s sm k (Nat.prime_of_mem_primeFactors km)
  have total := sum_le_sum bound
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  rw [sum_add_distrib, sum_const, smul_eq_mul, five, ←mul_sum] at total
  rw [ant_card D] at many
  omega

#print axioms atb_cube

end FiveSeedForest
