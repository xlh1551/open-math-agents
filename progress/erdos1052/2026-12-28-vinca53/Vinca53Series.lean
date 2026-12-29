import Viola53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {m r : ℕ} {L : Finset ℕ}

theorem vnc_nonneg (lo : 1 < m) : 0 ≤ arn_weight m :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast lo.le))

theorem vnc_mono (lo : 1 < m) (le : m ≤ r) : arn_weight r ≤ arn_weight m :=
  one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast lo))
    (sub_le_sub (by exact_mod_cast le) le_rfl)

/-- Distinct shifts which are powers of two give a geometric tail
with ratio at most one half, starting at any lower bound m. -/
theorem vnc_series (lo : 1 < m) (size : ∀ q ∈ L, m ≤ q)
    (form : ∀ q ∈ L, ∃ i : ℕ, q+1 = 2^i) :
    (∑ q ∈ L, arn_weight q) ≤ 2 * arn_weight m := by
  induction L using Finset.strongInductionOn generalizing m with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with nil | ne
    · rw [nil, sum_empty]
      exact mul_nonneg (by norm_num) (vnc_nonneg lo)
    let r := L.min' ne
    have rm : r ∈ L := min'_mem L ne
    have big := lo.trans_le (size r rm)
    obtain ⟨i, eq⟩ := form r rm
    have next (q : ℕ) (qm : q ∈ L.erase r) : 2*r-1 ≤ q := by
      obtain ⟨miss, hit⟩ := mem_erase.mp qm
      obtain ⟨j, shift⟩ := form q hit
      have least : r ≤ q := min'_le L q hit
      have lt : i < j := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        omega
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i+1 ≤ j from lt)
      rw [pow_succ, ←eq, ←shift] at bound
      omega
    have tail := ih (L.erase r) (erase_ssubset rm) (by omega : 1 < 2*r-1)
      next (fun q qm => form q (mem_of_mem_erase qm))
    have half : 2 * arn_weight (2*r-1) = arn_weight r := by
      unfold arn_weight
      rw [Nat.cast_sub (by omega : 1 ≤ 2*r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [show (2:ℚ)*r-1-1 = 2*(r-1) by ring, ←mul_div_assoc,
        mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
    rw [half] at tail
    rw [←add_sum_erase _ _ rm]
    linarith only [tail, vnc_mono lo (size r rm)]

#print axioms vnc_nonneg
#print axioms vnc_mono
#print axioms vnc_series

end FiveSeedForest
