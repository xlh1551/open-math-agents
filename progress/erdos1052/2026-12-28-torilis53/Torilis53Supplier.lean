import Tilia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n r t : ℕ} {S : Finset ℕ}

/-- The prime index of the descended supplier cannot divide
82482 = 6 * 59 * 233. -/
theorem trx_exception (pr : r.Prime) (tp : t.Prime) (big : 13 ≤ t)
    (res : t % 6 = 1) (small : 2*t < r) (ord : orderOf (-2 : ZMod r) = t) :
    r ≠ 82483 := by
  let : Fact r.Prime := ⟨pr⟩
  have nz : (-2 : ZMod r) ≠ 0 := by
    intro h
    have zero : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    have := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have div : t ∣ r-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  intro eq
  rw [eq, show 82483-1 = 6*(59*233) by decide] at div
  rcases tp.dvd_mul.mp div with six | rest
  · have := Nat.le_of_dvd (by decide : 0 < 6) six
    omega
  rcases tp.dvd_mul.mp rest with left | right
  · have := (Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 59)).mp left
    omega
  have := (Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 233)).mp right
  omega

/-- Retain the residue and exceptional-value exclusion together with
the same supplier that lies outside the selected terminals. -/
theorem trx_supplier (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    ∃ r ∈ anchorForest n S, r ∉ lotKeys ∧ r ≠ 82483 ∧ r % 8 = 3 ∧
      ∃ z ∈ S, z ∣ r+1 := by
  obtain ⟨t, Q, _, tp, big, res, _, eq, _, _, _, _, factors,
    r, _, pr, dv, _, _, _, rem, z, sm, _, hit⟩ := arn_complete D large
  obtain ⟨inside, ord, small⟩ := factors r pr dv
  have power : r ∣ 2^t+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
  have rm : r ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    exact inside
  exact ⟨r, mem_erase.mpr ⟨by omega, rm⟩, teu_absent pr big res small ord rem power,
    trx_exception pr tp big res small ord, rem, z, sm, hit⟩

#print axioms trx_exception
#print axioms trx_supplier

end FiveSeedForest
