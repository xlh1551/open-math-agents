import CorianderTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k v z : ℕ} {S W : Finset ℕ}

def cdrL (b : Bool) : ℚ := (cdrNum b : ℚ)/8191
def cdrC (b : Bool) (q : ℕ) : ℚ := (cdrScale b q : ℚ)/1000000

theorem cdr_rate (b : Bool) : 1 ≤ cdrL b := by
  cases b <;> norm_num [cdrL, cdrNum]

theorem cdr_unit (b : Bool) (q : ℕ) : 0 ≤ cdrC b q ∧ cdrC b q ≤ 1 := by
  have hi : (cdrScale b q : ℚ) ≤ 1000000 := by exact_mod_cast cdr_bounds b q
  unfold cdrC
  exact ⟨by positivity, by linarith only [hi]⟩

theorem cdr_test {b : Bool} (h : cdrTest b q k v z) :
    cdrL b ^ v * (1 + (z:ℚ)/1000000) ≤
      (k:ℚ) * (cdrC b q + q*(cdrL b ^ v - 1)) := by
  unfold cdrTest at h
  have cast : (cdrNum b : ℚ) ^ v * (1000000 + z) + (k:ℚ) * q * 1000000 * (8191:ℚ) ^ v ≤
      (k:ℚ) * (8191 ^ v * (cdrScale b q : ℚ) + (q:ℚ) * 1000000 * (cdrNum b : ℚ) ^ v) := by
    exact_mod_cast h
  unfold cdrL cdrC
  rw [div_pow]
  field_simp
  linarith only [cast]

theorem cdr_edge (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    cdrL b ^ branchCost r * (1 + cdrC b r) ≤
      (k:ℚ) * (cdrC b q + q*(cdrL b ^ branchCost r - 1)) := by
  obtain ⟨rem, no, h14, h26, val⟩ := chr_multiplier D C rm qm eq least
  have qp := (ced_spec D (C.1 qm)).1
  have lo : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
  have hv : 1 ≤ padicValNat 2 k := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  unfold branchCost
  rw [val]
  by_cases hit : q ∈ cdrKeys
  · by_cases big : 302 ≤ k
    · have rate : cdrL b ≤ cdrL b ^ padicValNat 2 k := by
        simpa only [pow_one] using pow_le_pow_right₀ (cdr_rate b) hv
      apply chr_extend (a := 302) (by norm_num) (by exact_mod_cast big) lo
        (cdr_rate b) rate (cdr_unit b q).1 (cdr_unit b r).2
      simpa only [pow_one, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
        using cdr_test (cdr_big b hit)
    obtain ⟨h62, h74, h86⟩ := cnf_tests D C rm qm eq least
    have small : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,
        146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296] := by
      have cert : ∀ i ∈ List.range 302, i%6 = 2 → ¬5 ∣ i →
          i ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,
              146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296] := by
        decide +kernel
      exact cert k (List.mem_range.mpr (lt_of_not_ge big)) rem no
    have same : q*k-1 = r := by omega
    have rp : (q*k-1).Prime := by rw [same]; exact (ced_spec D (C.1 rm)).1
    have e := cdr_test (cdr_small b hit small h14 h26 h62 h74 h86 rp)
    rw [same] at e
    exact e
  have hk : (2:ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  by_cases wide : b = true ∧ 8192 ≤ q
  · obtain ⟨rfl, hq⟩ := wide
    have rate : cdrL true ≤ cdrL true ^ padicValNat 2 k := by
      simpa only [pow_one] using pow_le_pow_right₀ (cdr_rate true) hv
    apply chr_extend le_rfl hk lo (cdr_rate true) rate (cdr_unit true q).1 (cdr_unit true r).2
    have low : (8192:ℚ) ≤ q := by exact_mod_cast hq
    unfold cdrC
    rw [cdr_zero hq]
    norm_num [cdrL, cdrNum]
    linarith only [low]
  apply chr_extend le_rfl hk lo le_rfl (one_le_pow₀ (cdr_rate b))
    (cdr_unit b q).1 (cdr_unit b r).2
  unfold cdrC
  rw [cdr_default b hit, if_neg wide]
  norm_num

#print axioms cdr_rate
#print axioms cdr_unit
#print axioms cdr_test
#print axioms cdr_edge

end FiveSeedForest
