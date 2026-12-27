import CaspiaSieve

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a b p i e H f y : ℕ}

theorem csp_peel (pp : p.Prime) (div : a ∣ p^e*b) :
    ∃ j z : ℕ, a = p^j*z ∧ z ∣ b := by
  induction e generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at div
    exact ⟨0, a, by simp, div⟩
  | succ e ih =>
    rw [pow_succ', mul_assoc] at div
    by_cases hit : p ∣ a
    · obtain ⟨c, rfl⟩ := hit
      obtain ⟨j, z, eq, dz⟩ := ih (Nat.dvd_of_mul_dvd_mul_left pp.pos div)
      exact ⟨j+1, z, by rw [pow_succ', mul_assoc, eq], dz⟩
    exact ih ((pp.coprime_iff_not_dvd.mpr hit).symm.dvd_of_dvd_mul_left div)

def cspPowers (p H : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, y => if y ≤ H then y :: cspPowers p H f (p*y) else []

theorem csp_powers (pp : p.Prime) (h : p^i*y ≤ H) (lim : i < f) :
    p^i*y ∈ cspPowers p H f y := by
  induction f generalizing i y with
  | zero => omega
  | succ f ih =>
    have lo := (Nat.le_mul_of_pos_left y (pow_pos pp.pos i)).trans h
    rw [cspPowers, if_pos lo]
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ, mul_assoc] at h ⊢
      exact List.mem_cons.mpr (Or.inr (ih h (by omega)))

theorem csp_limit (pp : p.Prime) (yp : 0 < y) (h : p^i*y ≤ H) (cap : H ≤ 2^50) :
    i < 51 := by
  have le : 2^i ≤ (2:ℕ)^50 :=
    (Nat.pow_le_pow_left pp.two_le i).trans
      ((Nat.le_mul_of_pos_right _ yp).trans (h.trans cap))
  have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp le
  omega

#print axioms csp_peel
#print axioms csp_powers
#print axioms csp_limit

end FiveSeedForest
