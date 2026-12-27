import AmaryllisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B M δ N R r u v p : ℕ} {W : Finset (ℕ×ℕ)}

theorem amy_offset (mp : 0<M) (dp : 0<δ) (cover : AlyCover M)
    (large : 9≤r) (big : 2^(64*r)≤N) (sub : W⊆alnBox N)
    (hits : ∀ z∈W, ∃ h : ℕ, h.Prime ∧ allmNorm (M*z.1,M*z.2+1)=4*h+δ ∧ 2^(31*r)<h) :
    20*(r:ℚ)*alyEuler M*W.card ≤ (101/100:ℚ)*N^2*amyF M δ := by
  have cv : AlyCover (M*δ) :=
    fun p pp sm => dvd_mul_of_dvd_left (cover p pp sm) δ
  have bound := aly_count (mul_pos mp dp) cv (dvd_mul_right M δ) (dvd_mul_left δ M) big sub hits
  have step : (2:ℚ)^9≤2^r := pow_le_pow_right₀ (by norm_num) large
  have small : (1:ℚ)+3/2^r≤101/100 := by
    have h : (3:ℚ)/2^r≤1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith only [step])
    linarith only [h]
  calc
    _ = 20*(r:ℚ)*alyEuler (M*δ)*W.card*amyF M δ := by
      rw [←amy_identity mp dp]
      ring
    _ ≤ (N:ℚ)^2*(1+3/2^r)*amyF M δ :=
      mul_le_mul_of_nonneg_right bound (zero_le_one.trans (amy_one M δ))
    _ ≤ (N:ℚ)^2*(101/100)*amyF M δ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left small (sq_nonneg _)) (zero_le_one.trans (amy_one M δ))
    _ = _ := by ring

#print axioms amy_offset

end FiveSeedForest
