import CanterburySmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b c d p v K L A : ℕ} {S : Finset ℕ}

theorem ctb_no13 (D : Data n S) : ¬13 ∣ padicValNat 2 n := by
  intro dv
  have seed := arn_restrict (arn_start D) dv
  obtain ⟨_, split, _⟩ := arn_branch D seed (by decide) (by decide) (show Nat.Prime 2731 by norm_num)
  omega

theorem ctb_prime (D : Data n S) (pp : p.Prime) (dv : p ∣ padicValNat 2 n) :
    p = 7 ∨ 19 ≤ p := by
  have res := index_one_mod_six D pp dv
  have ne : p ≠ 13 := fun h => ctb_no13 D (h ▸ dv)
  have := pp.two_le
  omega

-- The only exceptional prime 7 has multiplicity at most one.
theorem ctb_four (D : Data n S) (dv : c ∣ padicValNat 2 n) :
    c.divisors.card^4 ≤ 3*c := by
  have cp := Nat.pos_of_dvd_of_pos dv (arn_start D).odd.pos
  have bound : ∀ p ∈ c.primeFactors,
      (c.factorization p+1)^4 ≤ (if p ∈ ({7}:Finset ℕ) then 3 else 1)*p^c.factorization p := by
    intro p m
    obtain ⟨pp, hit, _⟩ := Nat.mem_primeFactors.mp m
    simp only [mem_singleton]
    rcases ctb_prime D pp (hit.trans dv) with eq|large
    · subst p
      have lim : c.factorization 7 < 2 := by
        by_contra! bad
        have sq := (pp.pow_dvd_iff_le_factorization cp.ne').mpr bad
        exact aph_no49 D (sq.trans dv)
      have pos := pp.factorization_pos_of_dvd cp.ne' hit
      rw [if_pos rfl, show c.factorization 7 = 1 by omega]
      decide
    rw [if_neg (by omega : p ≠ 7), one_mul]
    apply (Nat.pow_le_pow_left (show c.factorization p+1 ≤ 2^c.factorization p
      from Nat.lt_two_pow_self) 4).trans
    rw [←pow_mul, mul_comm _ 4, pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2^4 ≤ p) _
  simpa only [card_singleton, pow_one] using
    ctb_collect (L:=4) (B:=3) cp (by decide) {7} bound

#print axioms ctb_no13
#print axioms ctb_prime
#print axioms ctb_four

end FiveSeedForest
