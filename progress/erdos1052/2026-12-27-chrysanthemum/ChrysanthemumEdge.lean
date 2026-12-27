import ChrysanthemumForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k v z : ℕ} {S W : Finset ℕ}

def chrL (b : Bool) : ℚ := (chrNum b : ℚ)/1250
def chrC (b : Bool) (q : ℕ) : ℚ := (chrScale b q : ℚ)/1000000

theorem chr_rate (b : Bool) : 1 ≤ chrL b := by
  cases b <;> norm_num [chrL, chrNum]

theorem chr_unit (b : Bool) (q : ℕ) : 0 ≤ chrC b q ∧ chrC b q ≤ 1 := by
  have hi : (chrScale b q : ℚ) ≤ 1000000 := by exact_mod_cast chr_bounds b q
  unfold chrC
  exact ⟨by positivity, by linarith only [hi]⟩

theorem chr_test {b : Bool} (h : chrTest b q k v z) :
    chrL b ^ v * (1 + (z:ℚ)/1000000) ≤
      (k:ℚ) * (chrC b q + q*(chrL b ^ v - 1)) := by
  unfold chrTest at h
  have cast : (chrNum b : ℚ) ^ v * (1000000 + z) + (k:ℚ) * q * 1000000 * (1250:ℚ) ^ v ≤
      (k:ℚ) * (1250 ^ v * (chrScale b q : ℚ) + (q:ℚ) * 1000000 * (chrNum b : ℚ) ^ v) := by
    exact_mod_cast h
  unfold chrL chrC
  rw [div_pow]
  field_simp
  linarith only [cast]

-- Increasing the weight adds at least a*q times its increment on the right.
-- This handles the entire tail, and also the default coefficient at k ≥ 2.
theorem chr_extend {a k q w u c z : ℚ} (ha : 2 ≤ a) (hk : a ≤ k) (hq : 1 ≤ q)
    (hw : 1 ≤ w) (hu : w ≤ u) (hc : 0 ≤ c) (hz : z ≤ 1)
    (base : w * (1+1) ≤ a * (c + q*(w-1))) :
    u * (1+z) ≤ k * (c + q*(u-1)) := by
  have aq : 2 ≤ a*q := ha.trans (le_mul_of_one_le_right (by linarith only [ha]) hq)
  have gain := mul_le_mul_of_nonneg_right aq (sub_nonneg.mpr hu)
  have pos := hw.trans hu
  calc
    _ ≤ u * (1+1) := mul_le_mul_of_nonneg_left (by linarith only [hz]) (zero_le_one.trans pos)
    _ ≤ a * (c + q*(u-1)) := by linarith only [base, gain]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk
      (add_nonneg hc (mul_nonneg (zero_le_one.trans hq) (sub_nonneg.mpr pos)))

theorem chr_edge (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    chrL b ^ branchCost r * (1 + chrC b r) ≤
      (k:ℚ) * (chrC b q + q*(chrL b ^ branchCost r - 1)) := by
  obtain ⟨rem, no, h14, h26, val⟩ := chr_multiplier D C rm qm eq least
  have qp := (ced_spec D (C.1 qm)).1
  have lo : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
  have hv : 1 ≤ padicValNat 2 k := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  unfold branchCost
  rw [val]
  by_cases hit : q ∈ chrKeys
  · by_cases big : 38 ≤ k
    · have rate : chrL b ≤ chrL b ^ padicValNat 2 k := by
        simpa only [pow_one] using pow_le_pow_right₀ (chr_rate b) hv
      apply chr_extend (a := 38) (by norm_num) (by exact_mod_cast big) lo
        (chr_rate b) rate (chr_unit b q).1 (chr_unit b r).2
      simpa only [pow_one, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
        using chr_test (chr_big b hit)
    have small : k ∈ [2,8,14,26,32] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have same : q*k-1 = r := by omega
    have rp : (q*k-1).Prime := by rw [same]; exact (ced_spec D (C.1 rm)).1
    have e := chr_test (chr_small b hit small h14 h26 rp)
    rw [same] at e
    exact e
  have hk : (2:ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  apply chr_extend le_rfl hk lo le_rfl (one_le_pow₀ (chr_rate b))
    (chr_unit b q).1 (chr_unit b r).2
  unfold chrC
  rw [chr_default b hit]
  norm_num

#print axioms chr_rate
#print axioms chr_unit
#print axioms chr_test
#print axioms chr_extend
#print axioms chr_edge

end FiveSeedForest
