import LindenBlocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_gap (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) (rp : 0<r) (dv : q∣2^r-1) :
    u<2^264*r := by
  by_contra! high
  have wide : q≤2^r := by
    have lt : 1<2^r := one_lt_pow₀ (by decide) rp.ne'
    exact (Nat.le_of_dvd (by omega) dv).trans (Nat.sub_le _ _)
  obtain ⟨t,ht⟩ := dv
  have base : 2^r=1+q*t := by omega
  obtain ⟨i,k,p,kp,pp,le,X,Y,z,hit,mix,short⟩ := linden_first nine eq legal base wide rp high
  by_cases zero : elmDistance X Y=0
  · have div := linden_zero (beech_odd eq (by omega)) hit mix zero
    have bound := ivy_gap nine eq no rp base (Nat.mul_pos kp pp) div
    have small := Nat.mul_le_mul (show k≤2^126 by omega) (show p≤2^126 by omega)
    have := Nat.mul_le_mul_right r small
    rw [mul_comm r] at bound
    omega
  exact linden_nonzero nine eq legal base wide rp high le hit mix short (Nat.pos_of_ne_zero zero)

theorem linden_bound (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) : u<2^264*ivySize q := by
  have room := ivy_room q
  by_cases big : 2*ivySize q≤u
  · obtain ⟨r,rp,rl,dv,_⟩ := ivy_return nine eq no legal big
    exact (linden_gap nine eq no legal rp dv).trans_le (Nat.mul_le_mul_left _ rl)
  omega

theorem linden_sublinear (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) : u^32<2^8701*q^15 := by
  have bound := Nat.pow_lt_pow_left (linden_bound nine eq no legal) (by decide : 32≠0)
  rw [mul_pow,←pow_mul] at bound
  apply bound.trans_le
  apply (Nat.mul_le_mul_left _ (ivy_scale (by omega : 0<q))).trans
  rw [←mul_assoc,←pow_add]

#print axioms linden_gap
#print axioms linden_bound
#print axioms linden_sublinear

end FiveSeedForest
