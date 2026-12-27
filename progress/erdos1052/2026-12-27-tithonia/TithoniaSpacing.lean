import TithoniaCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {d k H T g m : ℕ} {X D : ℤ}

theorem tth_exponential (big : 5≤d) : 4*d+2<2^d := by
  induction d, big using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ];omega

theorem tth_spacing (tt : T=2^d) (hh : H=2^k)
    (large : 2*(g+1)<T) (sign : X=H ∨ X= -(H:ℤ))
    (dd : D=(T:ℤ)^2-X*T)
    (lim : -(((g:ℤ)+1)*H)≤D ∧ D≤((g:ℤ)+1)*H) :
    D=0 ∧ H=T := by
  have hd : 0<H := by rw [hh];positivity
  have hp : (0:ℤ)<H := by omega
  have tp : (0:ℤ)<T := by omega
  have gap := mul_lt_mul_of_pos_right (show (2:ℤ)*(g+1)<T by omega) hp
  have near : ¬ ((H:ℤ)≤2*(T-X) ∨ (H:ℤ)≤2*(X-T)) := by
    rintro (left|right)
    · linarith only [dd,lim.2,gap,mul_le_mul_of_nonneg_right left tp.le]
    linarith only [dd,lim.1,gap,mul_le_mul_of_nonneg_right right tp.le]
  have xh : X=H := by omega
  have ht : H=T := by
    rcases lt_trichotomy k d with kd|same|dk
    · have : 2*H≤T := by rw [tt,hh,←pow_succ'];exact Nat.pow_le_pow_right (by decide) kd
      omega
    · rw [hh,tt,same]
    have : 2*T≤H := by rw [tt,hh,←pow_succ'];exact Nat.pow_le_pow_right (by decide) dk
    omega
  exact ⟨by rw [dd,xh,ht,sq,sub_self],ht⟩

theorem tth_multiplier (em : Even m) (kp : 0<k)
    (hz : X=2^k ∨ X= -(2^k)) (dv : X^2∣(tgtK m:ℤ)) :
    m=4*tgtK m ∧ tgtF m=1 ∧ 4^(k+1)∣m ∧ 16∣m := by
  have sqr : X^2=(4:ℤ)^k := by
    rcases hz with rfl|rfl <;> simp only [neg_sq,←pow_mul] <;>
      rw [Nat.mul_comm k 2,pow_mul] <;> norm_num
  rw [sqr] at dv
  have dn : 4^k∣tgtK m := by exact_mod_cast dv
  have four := (pow_dvd_pow 4 (show 1≤k by omega)).trans dn
  rw [pow_one] at four
  have even := Nat.even_iff.mp em
  have mm : m=4*tgtK m ∧ tgtF m=1 := by
    unfold tgtK at four
    unfold tgtK tgtF
    split <;> split_ifs at four <;> omega
  have more : 4^(k+1)∣m := by
    rw [pow_succ']
    exact mm.1.symm ▸ Nat.mul_dvd_mul_left 4 dn
  exact ⟨mm.1,mm.2,more,(pow_dvd_pow 4 (show 2≤k+1 by omega)).trans more⟩

#print axioms tth_exponential
#print axioms tth_spacing
#print axioms tth_multiplier

end FiveSeedForest
