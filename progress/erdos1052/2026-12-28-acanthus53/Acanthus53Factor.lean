import Abelia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog Polynomial

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {s a d : ℕ}

/-- The indices that occur in X^a+1. -/
def acnIndices (a : ℕ) := (2*a).divisors \ a.divisors

noncomputable def acnValue (s d : ℕ) : ℕ := (eval (↑s) (cyclotomic d ℤ)).natAbs

/-- Factor X^(2a)-1, cancel X^a-1, and take absolute values. -/
theorem acn_product (hs : 1 < s) (ha : 0 < a) :
    ∏ d ∈ acnIndices a, acnValue s d = s^a+1 := by
  have poly := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left a 2) (by positivity)
  have val := congrArg (eval (s : ℤ)) poly
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at val
  have gt : 1 < (s : ℤ)^a := one_lt_pow₀ (by exact_mod_cast hs) ha.ne'
  have eq : ∏ d ∈ acnIndices a, eval (s : ℤ) (cyclotomic d ℤ) = (s : ℤ)^a+1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr gt.ne')
    unfold acnIndices
    rw [val, Nat.mul_comm 2 a, pow_mul]
    ring
  let ab : ℤ →* ℕ := { toFun := Int.natAbs, map_one' := rfl, map_mul' := Int.natAbs_mul }
  have h := congrArg ab eq
  rw [map_prod] at h
  change _ = ((s : ℤ)^a+1).natAbs at h
  rw [show (s : ℤ)^a+1 = ((s^a+1 : ℕ) : ℤ) by simp, Int.natAbs_natCast] at h
  exact h

theorem acn_large (hs : 3 ≤ s) (ha : 0 < a) (m : d ∈ acnIndices a) :
    2 < acnValue s d := by
  obtain ⟨big, miss⟩ := mem_sdiff.mp m
  have pos := Nat.pos_of_mem_divisors big
  have ne : d ≠ 1 := by
    rintro rfl
    exact miss (Nat.one_mem_divisors.mpr ha.ne')
  exact lt_of_le_of_lt (by omega : 2 ≤ s-1)
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < d) (by omega : s ≠ 1))

theorem acn_four (s : ℕ) (even : 2 ∣ a) : ¬4 ∣ s^a+1 := by
  obtain ⟨k, rfl⟩ := even
  rw [Nat.mul_comm 2 k, pow_mul]
  have sq : (s^k)^2 % 4 = 0 ∨ (s^k)^2 % 4 = 1 := by
    rw [Nat.pow_mod (s^k) 2 4]
    have small := Nat.mod_lt (s^k) (by decide : 0 < 4)
    interval_cases (s^k % 4) <;> decide
  omega

/-- Each factor has an odd prime divisor, even the unique factor that
absorbs the factor of two in the shifted power. -/
theorem acn_prime (hs : 3 ≤ s) (ha : 0 < a) (even : 2 ∣ a)
    (m : d ∈ acnIndices a) : ∃ q, q.Prime ∧ q ∣ acnValue s d ∧ Odd q := by
  apply (Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (acn_large hs ha m)).resolve_left
  intro four
  apply acn_four s even
  rw [←acn_product (by omega : 1 < s) ha]
  exact four.trans (dvd_prod_of_mem (acnValue s) m)

#print axioms acn_product
#print axioms acn_large
#print axioms acn_four
#print axioms acn_prime

end FiveSeedForest
