import OrdinaryLocalFibre
namespace OrdinaryDyadicSupport
open Finset
set_option maxHeartbeats 2000000

private theorem dyadic_mantissa {h k w : ℕ} {cap : ℚ} (wp : 1≤w) (lowCap : cap<257/256)
    (low : (2:ℚ)^k<2^h*257^w) (high : (2:ℚ)^h*257^w≤cap*2^k) :
    ∃j : ℕ, (2:ℚ)^j < (257/256:ℚ)^w ∧ (257/256:ℚ)^w≤cap*2^j := by
  have form : (2:ℚ)^h*257^w = 2^(h+8*w)*(257/256:ℚ)^w := by
    rw [pow_add,pow_mul, mul_assoc,←mul_pow]
    norm_num
  rw [form] at low high
  have bp : 0<(257/256:ℚ)^w := by positivity
  have b1 : (257/256:ℚ)≤(257/256:ℚ)^w := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257/256) wp
  have kk : h+8*w≤k := by
    by_contra! too
    have ex := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k≤h+8*w by omega)
    have gt := mul_lt_mul_of_pos_right (lowCap.trans_le b1) (show 0<(2:ℚ)^k by positivity)
    have lift := mul_le_mul_of_nonneg_right ex bp.le
    nlinarith only [gt,lift,high]
  let j := k-(h+8*w)
  have split : (2:ℚ)^k=2^(h+8*w)*2^j := by rw [←pow_add];congr 1;dsimp [j];omega
  rw [split] at low high
  refine ⟨j,(mul_lt_mul_iff_right₀ (by positivity)).mp low,?_⟩
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℚ)^(h+8*w))).mp
  linarith only [high]

private theorem exclude_segment {w j a b s : ℕ} {cap : ℚ}
    (wa : a≤w) (wb : w≤b) (cp : 0≤cap)
    (lower : cap*2^s < (257/256:ℚ)^a) (upper : (257/256:ℚ)^b < 2^(s+1))
    (lo : (2:ℚ)^j < (257/256:ℚ)^w) (hi : (257/256:ℚ)^w≤cap*2^j) : False := by
  have om : (1:ℚ)≤257/256 := by norm_num
  have hl := lower.trans_le (pow_le_pow_right₀ om wa)
  have hu := (pow_le_pow_right₀ om wb).trans_lt upper
  by_cases small : j≤s
  · exact (not_lt_of_ge hi) ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) small) cp).trans_lt hl)
  · have p := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show s+1≤j by omega)
    exact (not_lt_of_ge p) (lo.trans hu)

/-- The first positive power of 257 with normalized dyadic mantissa at most
5003/5000 is the 889th. The five intervals certify every smaller power. -/
theorem charge_ge_888 {h k v : ℕ} (low : (2:ℚ)^k<2^h*257^(v+1))
    (high : (2:ℚ)^h*257^(v+1)≤(5003/5000:ℚ)*2^k) : 888≤v := by
  obtain ⟨j,lo,hi⟩ := dyadic_mantissa (by omega) (by norm_num) low high
  by_contra! small
  let w := v+1
  change (2:ℚ)^j<(257/256:ℚ)^w at lo
  change (257/256:ℚ)^w≤_ at hi
  have bounds : 1≤w ∧ w≤888 := by dsimp [w];omega
  rcases (show (1≤w ∧ w≤177) ∨ (178≤w ∧ w≤355) ∨ (356≤w ∧ w≤533) ∨ (534≤w ∧ w≤711) ∨ (712≤w ∧ w≤888) by omega) with c|c|c|c|c
  · exact exclude_segment (s:=0) c.1 c.2 (by norm_num) (by decide +kernel) (by decide +kernel) lo hi
  · exact exclude_segment (s:=1) c.1 c.2 (by norm_num) (by decide +kernel) (by decide +kernel) lo hi
  · exact exclude_segment (s:=2) c.1 c.2 (by norm_num) (by decide +kernel) (by decide +kernel) lo hi
  · exact exclude_segment (s:=3) c.1 c.2 (by norm_num) (by decide +kernel) (by decide +kernel) lo hi
  · exact exclude_segment (s:=4) c.1 c.2 (by norm_num) (by decide +kernel) (by decide +kernel) lo hi

theorem window_889 : (2:ℚ)^(8*889+5) < 257^889 ∧ (257:ℚ)^889 ≤ (5003/5000)*2^(8*889+5) := by decide +kernel

#print axioms charge_ge_888
end OrdinaryDyadicSupport
