import HeliotropeRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem helio_base (h : GalVal k ((1+2^v)*((D:ℤ)+1)-1)) :
    (1+2^v)*(D+1) ≡ 1+2^k [MOD 2^(k+1)] := by
  unfold GalVal at h
  have hit := h.add_right 1
  rw [sub_add_cancel,add_comm ((2:ℤ)^k)] at hit
  rw [←Int.natCast_modEq_iff]
  push_cast
  exact hit

theorem helio_odd (ix : Ivy D) (vp : 4≤v) (lr : L%4≠0)
    (va : v≤a) (ar : a%4=0) (al : a<L) (lb : L<a+v)
    (root : (1+2^v)*(D+1) ≡ 1+2^L [MOD 2^(L+1)])
    (sum : 2^a+1=(1+2^v)*H) : False := by
  have ap : 1≤a := by omega
  have hp : 0<H := by
    by_contra! no
    rw [show H=0 by omega,mul_zero] at sum
    exact Nat.succ_ne_zero _ sum
  have high : 16≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have hs : 2*H<2^a := by nlinarith only [sum,Nat.mul_le_mul_right H high,hp]
  apply helio_odd_run ix ap al ar lr hp hs
  have odd : Odd (1+2^v) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 (by omega : v≠0);omega)
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm
  have div : (1+2^v)*2^a ≡ 2^a [MOD 2^(L+1)] := by
    rw [add_mul,one_mul,←pow_add]
    simpa only [add_zero] using (borage_zero (show L<v+a by omega)).add_left (2^a)
  have tail : (1+2^v)*2^L ≡ 2^L [MOD 2^(L+1)] := by
    rw [mul_comm];exact borage_low (Nat.odd_iff.mp odd)
  rw [mul_add,mul_add]
  refine ((root.add div).add tail).trans ?_
  rw [show 1+2^L+2^a+2^L=(1+2^v)*H+2^(L+1) by rw [←sum,pow_succ];omega]
  simpa only [add_zero] using (dvd_refl (2^(L+1))).modEq_zero_nat.add_left ((1+2^v)*H)

#print axioms helio_base
#print axioms helio_odd

end FiveSeedForest
