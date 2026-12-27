import ColumbineTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k v z : ℕ} {S W : Finset ℕ}

def cmbL (b : Bool) : ℚ := (cmbNum b : ℚ)/5999
def cmbC (b : Bool) (q : ℕ) : ℚ := (cmbScale b q : ℚ)/1000000

theorem cmb_rate (b : Bool) : 1 ≤ cmbL b := by
  cases b <;> norm_num [cmbL, cmbNum]

theorem cmb_unit (b : Bool) (q : ℕ) : 0 ≤ cmbC b q ∧ cmbC b q ≤ 1 := by
  have hi : (cmbScale b q : ℚ) ≤ 1000000 := by exact_mod_cast cmb_bounds b q
  unfold cmbC
  exact ⟨by positivity, by linarith only [hi]⟩

theorem cmb_test {b : Bool} (h : cmbTest b q k v z) :
    cmbL b ^ v * (1 + (z:ℚ)/1000000) ≤
      (k:ℚ) * (cmbC b q + q*(cmbL b ^ v - 1)) := by
  unfold cmbTest at h
  have cast : (cmbNum b : ℚ) ^ v * (1000000 + z) + (k:ℚ) * q * 1000000 * (5999:ℚ) ^ v ≤
      (k:ℚ) * (5999 ^ v * (cmbScale b q : ℚ) + (q:ℚ) * 1000000 * (cmbNum b : ℚ) ^ v) := by
    exact_mod_cast h
  unfold cmbL cmbC
  rw [div_pow]
  field_simp
  linarith only [cast]

theorem cmb_edge (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    cmbL b ^ branchCost r * (1 + cmbC b r) ≤
      (k:ℚ) * (cmbC b q + q*(cmbL b ^ branchCost r - 1)) := by
  obtain ⟨rem, no, h14, h26, val⟩ := chr_multiplier D C rm qm eq least
  have qp := (ced_spec D (C.1 qm)).1
  have lo : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
  have hv : 1 ≤ padicValNat 2 k := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  unfold branchCost
  rw [val]
  by_cases hit : q ∈ cmbKeys
  · by_cases big : 104 ≤ k
    · have rate : cmbL b ≤ cmbL b ^ padicValNat 2 k := by
        simpa only [pow_one] using pow_le_pow_right₀ (cmb_rate b) hv
      apply chr_extend (a := 104) (by norm_num) (by exact_mod_cast big) lo
        (cmb_rate b) rate (cmb_unit b q).1 (cmb_unit b r).2
      simpa only [pow_one, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
        using cmb_test (cmb_big b hit)
    have small : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have same : q*k-1 = r := by omega
    have rp : (q*k-1).Prime := by rw [same]; exact (ced_spec D (C.1 rm)).1
    have e := cmb_test (cmb_small b hit small h14 h26 rp)
    rw [same] at e
    exact e
  have hk : (2:ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  by_cases wide : b = true ∧ 6000 ≤ q
  · obtain ⟨rfl, hq⟩ := wide
    have rate : cmbL true ≤ cmbL true ^ padicValNat 2 k := by
      simpa only [pow_one] using pow_le_pow_right₀ (cmb_rate true) hv
    apply chr_extend le_rfl hk lo (cmb_rate true) rate (cmb_unit true q).1 (cmb_unit true r).2
    have low : (6000:ℚ) ≤ q := by exact_mod_cast hq
    unfold cmbC
    rw [cmb_zero hq]
    norm_num [cmbL, cmbNum]
    linarith only [low]
  apply chr_extend le_rfl hk lo le_rfl (one_le_pow₀ (cmb_rate b))
    (cmb_unit b q).1 (cmb_unit b r).2
  unfold cmbC
  rw [cmb_default b hit, if_neg wide]
  norm_num

#print axioms cmb_rate
#print axioms cmb_unit
#print axioms cmb_test
#print axioms cmb_edge

end FiveSeedForest
