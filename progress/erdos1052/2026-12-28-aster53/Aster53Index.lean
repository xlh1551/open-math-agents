import Anthemis53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k u t d j : ℕ} {S : Finset ℕ}

/-- Parametrize the indices by the divisors of the odd part.
Every divisor acquires exactly the same power of two. -/
theorem axp_row (t : ℕ) (odd : ¬2 ∣ u) :
    u.divisors.image (fun d => 2^(t+1)*d) = acnIndices (2^t*u) := by
  have pos : 0 < u := Nat.pos_of_ne_zero (fun eq => odd (by rw [eq]; exact dvd_zero _))
  have wide : 0 < (2:ℕ)^t*u := by positivity
  have rem : ((2:ℕ)^t*u).divMaxPow 2 = u :=
    congrArg Prod.snd (Nat.maxPowDvdDiv_of_pow_mul_eq wide.ne' rfl odd)
  have inj : Function.Injective (fun d : ℕ => 2^(t+1)*d) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity) eq
  apply eq_of_subset_of_card_le
  · intro x xm
    obtain ⟨d,dm,rfl⟩ := mem_image.mp xm
    apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩
    · rw [pow_succ',mul_assoc]
      exact Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors dm))
    intro m
    have bad := Nat.dvd_of_mem_divisors m
    rw [pow_succ,mul_assoc] at bad
    exact odd ((dvd_mul_right 2 d).trans (Nat.dvd_of_mul_dvd_mul_left (by positivity) bad))
  rw [card_image_of_injective _ inj, acn_card wide, rem]

#print axioms axp_row

/-- At a prime power the product is a sequence of the factors
for the successive powers, beginning with the dyadic one. -/
theorem axp_product (hs : 1 < s) (pr : k.Prime) (odd : ¬2 ∣ k) (t j : ℕ) :
    (∏ i ∈ range (j+1), acnValue s (2^(t+1)*k^i)) = (s^(2^t))^(k^j) + 1 := by
  have pos := pr.pos
  have no : ¬2 ∣ k^j := fun dv => odd (Nat.prime_two.dvd_of_dvd_pow dv)
  have inj : Function.Injective (fun d : ℕ => 2^(t+1)*d) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have prod := acn_product hs (by positivity : 0 < 2^t*k^j)
  rw [←axp_row t no, prod_image inj.injOn, Nat.prod_divisors_prime_pow pr,
    pow_mul s] at prod
  exact prod

#print axioms axp_product

/-- The identity also applies to the higher prime powers needed
when several additional qualifying indices are required. -/
theorem axp_factor (hs : 1 < s) (pr : k.Prime) (odd : ¬2 ∣ k) (t j : ℕ) :
    acnValue s (2^(t+1)*k^(j+1)) * ((s^(2^t))^(k^j) + 1) =
      (s^(2^t))^(k^(j+1)) + 1 := by
  have more := axp_product hs pr odd t (j+1)
  rw [prod_range_succ_comm, axp_product hs pr odd t j] at more
  exact more

#print axioms axp_factor

/-- The pair at a divisor d of the odd part of the exponent at s. -/
noncomputable def axpPair (n s d : ℕ) : Σ _s : ℕ, ℕ :=
  ⟨s,2^(padicValNat 2 (n.factorization s)+1)*d⟩

theorem axp_pair (D : Data n S) (sm : s ∈ S)
    (dv : d ∣ (n.factorization s).divMaxPow 2) (ne : d ≠ 1) :
    axpPair n s d ∈ acnPairs n S \ antDyads n S := by
  have pos := (acn_base D sm).2
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) pos.ne'
  have nz : (n.factorization s).divMaxPow 2 ≠ 0 := by
    intro h
    rw [h] at odd
    exact odd (dvd_zero _)
  have row := axp_row (padicValNat 2 (n.factorization s)) odd
  rw [Nat.pow_padicValNat_mul_divMaxPow] at row
  apply mem_sdiff.mpr
  constructor
  · apply mem_sigma.mpr
    refine ⟨sm,?_⟩
    change (axpPair n s d).2 ∈ acnIndices (n.factorization s)
    rw [←row]
    exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr ⟨dv,nz⟩,rfl⟩
  intro m
  obtain ⟨r,_,same⟩ := mem_image.mp m
  have eq : r = s := congrArg Sigma.fst same
  subst r
  have second : 2^(padicValNat 2 (n.factorization s)+1) =
      2^(padicValNat 2 (n.factorization s)+1)*d := congrArg (fun z : Σ _s : ℕ, ℕ => z.2) same
  exact ne (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(padicValNat 2
    (n.factorization s)+1)) (second.symm.trans (mul_one _).symm))

#print axioms axp_pair

end FiveSeedForest
