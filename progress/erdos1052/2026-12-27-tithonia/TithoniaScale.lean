import TithoniaRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a d k m : ℕ} {J H L b c x s z : ℤ}

theorem tth_valuation (an : a≠0) (m : ℕ) :
    padicValNat 2 (a^m)=m*padicValNat 2 a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,padicValNat.mul (pow_ne_zero m an) an,ih,Nat.succ_mul]

theorem tth_scale (bn : b≠0) (mp : 0<m) (dp : 0<d) (val : s.natAbs=2^d)
    (eq : b^m=s*c^m) :
    ∃ (k : ℕ) (z : ℤ), 0<k ∧ d=m*k ∧ (z=2^k ∨ z= -(2^k)) ∧ z*c=b := by
  have rel := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_mul,val,Int.natAbs_pow] at rel
  have nb := (Int.natAbs_pos.mpr bn).ne'
  have nc : c.natAbs≠0 := by
    intro hz
    rw [hz,zero_pow mp.ne',mul_zero] at rel
    exact (pow_ne_zero _ nb) rel
  have check := congrArg (padicValNat 2) rel
  rw [tth_valuation nb,padicValNat.mul (pow_ne_zero _ (by decide : (2:ℕ)≠0))
    (pow_ne_zero _ nc),padicValNat.prime_pow,tth_valuation nc] at check
  have dv : m∣d := by
    have hd := Nat.dvd_sub (dvd_mul_right m (padicValNat 2 b.natAbs))
      (dvd_mul_right m (padicValNat 2 c.natAbs))
    rwa [check,Nat.add_sub_cancel] at hd
  obtain ⟨k,hk⟩ := dv
  have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ dp : 0<m*k)
  rw [hk,Nat.mul_comm m k,pow_mul,←mul_pow] at rel
  have sc : b.natAbs=((2:ℤ)^k*c).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    apply le_antisymm
    · exact (Nat.pow_le_pow_iff_left mp.ne').mp rel.le
    exact (Nat.pow_le_pow_iff_left mp.ne').mp rel.ge
  have signs : 2^k*c=b ∨ 2^k*c= -b := by omega
  rcases signs with h|h
  · exact ⟨k,2^k,kp,hk,Or.inl rfl,h⟩
  exact ⟨k,-(2^k),kp,hk,Or.inr rfl,by rw [neg_mul,h,neg_neg]⟩

theorem tth_obstruction (jp : 0<J) (hp : 2≤H) (mp : 0<m) (dp : 0<d)
    (val : s.natAbs=2^d) (eq : sldForm m s J (J*H) L=0) :
    ∃ (k : ℕ) (z : ℤ), 0<k ∧ d=m*k ∧ (z=2^k ∨ z= -(2^k)) ∧
      z^2*L=J*(1-z*H) ∧ z^2∣J := by
  have wj : 2*J≤J*H := by rw [mul_comm];exact mul_le_mul_of_nonneg_left hp jp.le
  have sp : 1<s.natAbs := by rw [val];exact one_lt_pow₀ (by decide) dp.ne'
  obtain ⟨c,x,nz,quad,eq'⟩ := tth_root jp wj sp mp eq
  obtain ⟨k,z,kp,hk,hz,zc⟩ := tth_scale (mul_ne_zero jp.ne' nz) mp dp val eq'
  have link : z^2*L=J*(1-z*H) := by
    apply mul_left_cancel₀ (mul_ne_zero jp.ne' (pow_ne_zero 2 nz))
    linear_combination -z^2*quad + (z*c+J*x-z*J*H*x)*zc
  refine ⟨k,z,kp,hk,hz,link,L*(1+z*H)+J*H^2,?_⟩
  linear_combination -(1+z*H)*link

#print axioms tth_valuation
#print axioms tth_scale
#print axioms tth_obstruction

end FiveSeedForest
