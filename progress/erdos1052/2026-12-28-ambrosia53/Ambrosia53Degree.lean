import Amaryllis53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

open Polynomial

variable {n a d k s : ℕ} {S : Finset ℕ} {z : Σ _s : ℕ, ℕ}

/-- An index newly appearing among the divisors of twice a has
odd complementary divisor. Its totient retains every factor of two
that divided a. -/
theorem abx_degree (ha : 0 < a) (level : 2^k ∣ a) (dm : d ∈ acnIndices a) :
    2^k ≤ d.totient := by
  obtain ⟨high,miss⟩ := mem_sdiff.mp dm
  have pos := Nat.pos_of_mem_divisors high
  obtain ⟨u,eq⟩ := Nat.dvd_of_mem_divisors high
  have odd : ¬2 ∣ u := by
    rintro ⟨v,hv⟩
    have deq : a = d*v := by
      apply Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
      rw [eq,hv,mul_left_comm]
    exact miss (Nat.mem_divisors.mpr ⟨⟨v,deq⟩,ha.ne'⟩)
  have wide : 2^(k+1) ∣ d*u := by
    rw [← eq,pow_succ']
    exact Nat.mul_dvd_mul_left _ level
  have co := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left (k+1)
  have dv : 2^(k+1) ∣ d := co.dvd_of_dvd_mul_right wide
  have bound := Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd dv)
  rw [Nat.totient_prime_pow_succ Nat.prime_two, show (2:ℕ)-1 = 1 by decide, mul_one] at bound
  exact bound

/-- The smallest lower bound occurs at the repeated base 17.
Truncating the other levels keeps the numerical check short. -/
theorem abx_bases : ∀ s ∈ crlLabels 53,
    2^2048 ≤ (s-1)^(2^min 11 (yrrLevel s)) := by
  decide +kernel

theorem abx_factor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (four : 4 ∣ n.factorization 11)
    (zm : z ∈ acnPairs n S) : 2^2048 < acnFactor z := by
  obtain ⟨sm,dm⟩ := mem_sigma.mp zm
  obtain ⟨low,pos⟩ := acn_base D sm
  have level := (pow_dvd_pow 2 (min_le_right 11 (yrrLevel z.1))).trans
    (yrr_level D large shape four sm)
  have bound := abx_degree pos level dm
  obtain ⟨high,miss⟩ := mem_sdiff.mp dm
  have dp := Nat.pos_of_mem_divisors high
  have ne : z.2 ≠ 1 := by
    intro eq
    rw [eq] at miss
    exact miss (Nat.one_mem_divisors.mpr pos.ne')
  calc
    _ ≤ (z.1-1)^(2^min 11 (yrrLevel z.1)) := abx_bases z.1 (shape ▸ sm)
    _ ≤ (z.1-1)^z.2.totient := Nat.pow_le_pow_right (by omega) bound
    _ < acnFactor z := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
      (by omega : 1 < z.2) (by omega : z.1 ≠ 1)

#print axioms abx_degree
#print axioms abx_bases
#print axioms abx_factor

end FiveSeedForest
