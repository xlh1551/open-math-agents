import CotinusTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k v z : ℕ} {S W : Finset ℕ}

def ctiL (b : Bool) : ℚ := (ctiNum b : ℚ)/12999
def ctiC (b : Bool) (q : ℕ) : ℚ := (ctiScale b q : ℚ)/1000000

theorem cti_rate (b : Bool) : 1 ≤ ctiL b := by
  cases b <;> norm_num [ctiL, ctiNum]

theorem cti_unit (b : Bool) (q : ℕ) : 0 ≤ ctiC b q ∧ ctiC b q ≤ 1 := by
  have hi : (ctiScale b q : ℚ) ≤ 1000000 := by exact_mod_cast cti_bounds b q
  unfold ctiC
  exact ⟨by positivity, by linarith only [hi]⟩

theorem cti_test {b : Bool} (h : ctiTest b q k v z) :
    ctiL b ^ v * (1 + (z:ℚ)/1000000) ≤
      (k:ℚ) * (ctiC b q + q*(ctiL b ^ v - 1)) := by
  unfold ctiTest at h
  have cast : (ctiNum b : ℚ) ^ v * (1000000 + z) + (k:ℚ) * q * 1000000 * (12999:ℚ) ^ v ≤
      (k:ℚ) * (12999 ^ v * (ctiScale b q : ℚ) + (q:ℚ) * 1000000 * (ctiNum b : ℚ) ^ v) := by
    exact_mod_cast h
  unfold ctiL ctiC
  rw [div_pow]
  field_simp
  linarith only [cast]

theorem cti_edge (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    ctiL b ^ branchCost r * (1 + ctiC b r) ≤
      (k:ℚ) * (ctiC b q + q*(ctiL b ^ branchCost r - 1)) := by
  obtain ⟨rem, no, _, _, val⟩ := chr_multiplier D C rm qm eq least
  have qp := (ced_spec D (C.1 qm)).1
  have lo : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
  have hv : 1 ≤ padicValNat 2 k := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  unfold branchCost
  rw [val]
  by_cases hit : q ∈ ctiKeys
  · by_cases big : 500 ≤ k
    · have rate : ctiL b ≤ ctiL b ^ padicValNat 2 k := by
        simpa only [pow_one] using pow_le_pow_right₀ (cti_rate b) hv
      apply chr_extend (a := 500) (by norm_num) (by exact_mod_cast big) lo
        (cti_rate b) rate (cti_unit b q).1 (cti_unit b r).2
      simpa only [pow_one, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
        using cti_test (cti_big b hit)
    have spec : ∀ p ∈ ctiOutside, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ S := by
      rcases D.shape with e|e <;> rw [e] <;> decide +kernel
    have bound : ∀ p ∈ ctiOutside, p ∣ k → q < p ∧ p%6 = 1 := by
      intro p pm dv
      obtain ⟨pr, ne, out⟩ := spec p pm
      have hit : p ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
      exact ⟨cnf_strict D C rm qm eq least pr ne out dv,
        (ced_spec D (C.1 (chr_child D C rm pr ne out hit))).2⟩
    have small : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296,302,308,314,326,332,338,344,356,362,368,374,386,392,398,404,416,422,428,434,446,452,458,464,476,482,488,494] := by
      have cert : ∀ i ∈ List.range 500, i%6 = 2 → ¬5 ∣ i →
          i ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296,302,308,314,326,332,338,344,356,362,368,374,386,392,398,404,416,422,428,434,446,452,458,464,476,482,488,494] := by
        decide +kernel
      exact cert k (List.mem_range.mpr (lt_of_not_ge big)) rem no
    have same : q*k-1 = r := by omega
    have rp : (q*k-1).Prime := by rw [same]; exact (ced_spec D (C.1 rm)).1
    have e := cti_test (cti_small b hit small bound rp)
    rw [same] at e
    exact e
  have hk : (2:ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  by_cases wide : b = true ∧ 13000 ≤ q
  · obtain ⟨rfl, hq⟩ := wide
    have rate : ctiL true ≤ ctiL true ^ padicValNat 2 k := by
      simpa only [pow_one] using pow_le_pow_right₀ (cti_rate true) hv
    apply chr_extend le_rfl hk lo (cti_rate true) rate (cti_unit true q).1 (cti_unit true r).2
    have low : (13000:ℚ) ≤ q := by exact_mod_cast hq
    unfold ctiC
    rw [cti_zero hq]
    norm_num [ctiL, ctiNum]
    linarith only [low]
  apply chr_extend le_rfl hk lo le_rfl (one_le_pow₀ (cti_rate b))
    (cti_unit b q).1 (cti_unit b r).2
  unfold ctiC
  rw [cti_default b hit, if_neg wide]
  norm_num

#print axioms cti_rate
#print axioms cti_unit
#print axioms cti_test
#print axioms cti_edge

end FiveSeedForest
