import Yarrow53Eleven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n s : ℕ} {S : Finset ℕ}

def yrrLevel (s : ℕ) : ℕ :=
  if s = 17 then 9 else if s = 19 then 13 else if s = 53 then 18 else 12

theorem yrr_level (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (four : 4 ∣ n.factorization 11)
    (sm : s ∈ S) : 2^yrrLevel s ∣ n.factorization s := by
  have listed : s ∈ crlLabels 53 := shape ▸ sm
  simp only [crlLabels, mem_insert, mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact yrr_eleven D four
    | exact dgt_19 D large sm
    | exact dgt_79 D large sm
    | exact euc_level D large sm
    | exact deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)

/-- The original order calculation applies at every level and
with any multiplier of the dyadic exponent. -/
theorem yrr_order {q j a : ℕ} (pr : q.Prime) (ne : q ≠ 2) (high : 2^j ∣ a)
    (hit : q ∣ s^a+1) : 2^(j+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨u, rfl⟩ := high
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [Nat.mul_comm (2^j) u, pow_mul] at v
  push_cast at v
  have neg : ((s : ZMod q)^u)^(2^j) = -1 := add_eq_zero_iff_eq_neg.mp v
  have nz : (s : ZMod q)^u ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at neg
    simp at neg
  have full : orderOf ((s : ZMod q)^u) = 2^(j+1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := j)
    · rw [neg]
      intro eq
      have two : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
      exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp two))
    rw [pow_succ, pow_mul, neg]
    norm_num
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [full] at dv
  exact dv

#print axioms yrr_level
#print axioms yrr_order

end FiveSeedForest
