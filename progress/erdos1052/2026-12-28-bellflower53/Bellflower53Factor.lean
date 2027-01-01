import Begonia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {s t k l : ℕ} {S : Finset ℕ}

/-- The four divisors are listed in the order used in the product below. -/
theorem bfl_divisors (pk : k.Prime) (pl : l.Prime) :
    (k*l).divisors = {k*l,k,l,1} := by
  ext d
  simp only [Nat.mem_divisors,mem_insert,mem_singleton]
  constructor
  · rintro ⟨dv,_⟩
    by_cases hit : k ∣ d
    · obtain ⟨a,rfl⟩ := hit
      have ld : a ∣ l := Nat.dvd_of_mul_dvd_mul_left pk.pos dv
      rcases (Nat.dvd_prime pl).mp ld with one|all
      · exact Or.inr (Or.inl (by rw [one,mul_one]))
      · exact Or.inl (by rw [all])
    have ld : d ∣ l := (pk.coprime_iff_not_dvd.mpr hit).symm.dvd_of_dvd_mul_left dv
    exact Or.inr (Or.inr ((Nat.dvd_prime pl).mp ld).symm)
  intro m
  refine ⟨?_,mul_ne_zero pk.ne_zero pl.ne_zero⟩
  rcases m with rfl|rfl|rfl|rfl
  · exact dvd_refl _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · exact one_dvd _

#print axioms bfl_divisors

/-- Product of the semiprime factor, the two first powers and the dyadic factor. -/
theorem bfl_product (hs : 1 < s) (pk : k.Prime) (pl : l.Prime)
    (lt : k < l) (odd : ¬2 ∣ k*l) (t : ℕ) :
    acnValue s (2^(t+1)*(k*l)) *
      (acnValue s (2^(t+1)*k) * (acnValue s (2^(t+1)*l) * (s^(2^t)+1))) =
      ((s^(2^t))^k)^l + 1 := by
  have kp := pk.pos
  have lp := pl.pos
  have big : l < k*l := lt_mul_of_one_lt_left lp pk.one_lt
  have low := pk.one_lt
  have fresh : k*l ∉ ({k,l,1} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have middle : k ∉ ({l,1} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have last : l ∉ ({1} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  have inj : Function.Injective (fun d : ℕ => 2^(t+1)*d) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have prod := acn_product hs (by positivity : 0 < 2^t*(k*l))
  rw [←axp_row t odd,prod_image inj.injOn,bfl_divisors pk pl,
    prod_insert fresh,prod_insert middle,prod_insert last,prod_singleton,
    mul_one,ang_value hs t,pow_mul s,pow_mul (s^(2^t))] at prod
  exact prod

#print axioms bfl_product

/-- Cross multiplication avoids division by either shifted power, even
when an excluded modulus has a common factor with one of them. -/
theorem bfl_factor (hs : 1 < s) (pk : k.Prime) (pl : l.Prime)
    (lt : k < l) (odd : ¬2 ∣ k*l) (t : ℕ) :
    acnValue s (2^(t+1)*(k*l)) * (((s^(2^t))^k+1)*((s^(2^t))^l+1)) =
      (((s^(2^t))^k)^l+1)*(s^(2^t)+1) := by
  have ok : ¬2 ∣ k := fun two => odd (dvd_mul_of_dvd_left two _)
  have ol : ¬2 ∣ l := fun two => odd (dvd_mul_of_dvd_right two _)
  have first := axp_factor hs pk ok t 0
  have second := axp_factor hs pl ol t 0
  simp only [zero_add,pow_zero,pow_one] at first second
  rw [←bfl_product hs pk pl lt odd t,←first,←second]
  ac_rfl

#print axioms bfl_factor

/-- The dyadic factor already absorbs the only factor of two. -/
theorem bfl_odd (hs : 1 < s) (base : s%2 = 1) (pk : k.Prime) (pl : l.Prime)
    (lt : k < l) (odd : ¬2 ∣ k*l) (lo : 1 ≤ t) :
    ¬2 ∣ acnValue s (2^(t+1)*(k*l)) := by
  have even : 2 ∣ s^(2^t)+1 := by
    have rem : s^(2^t)%2 = 1 := by
      rw [Nat.pow_mod,base,one_pow]
      decide
    omega
  intro two
  have four : 4 ∣ acnValue s (2^(t+1)*(k*l)) *
      (acnValue s (2^(t+1)*k) * (acnValue s (2^(t+1)*l) * (s^(2^t)+1))) :=
    mul_dvd_mul two (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right even _) _)
  rw [bfl_product hs pk pl lt odd t,←pow_mul,←pow_mul] at four
  exact acn_four s (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : t ≠ 0)) _) four

#print axioms bfl_odd

/-- A hit on the shift of the odd factor would give a hit on a
sum of products of shifted powers. -/
theorem bfl_qualify (hs : 1 < s) (base : s%2 = 1) (pk : k.Prime) (pl : l.Prime)
    (lt : k < l) (odd : ¬2 ∣ k*l) (lo : 1 ≤ t)
    (test : ∀ p ∈ S, ¬p^7 ∣
      (((s^(2^t))^k)^l+1)*(s^(2^t)+1) + ((s^(2^t))^k+1)*((s^(2^t))^l+1)) :
    antQualifies S ⟨s,2^(t+1)*(k*l)⟩ := by
  intro q _ alt p pm dv
  change acnValue s (2^(t+1)*(k*l)) = q ∨ acnValue s (2^(t+1)*(k*l)) = 2*q at alt
  have eq := alt.resolve_right fun twice => bfl_odd hs base pk pl lt odd lo
    (by rw [twice]; exact dvd_mul_right _ _)
  apply test p pm
  rw [←bfl_factor hs pk pl lt odd t,eq,←add_one_mul]
  exact dvd_mul_of_dvd_left dv _

#print axioms bfl_qualify

end FiveSeedForest
