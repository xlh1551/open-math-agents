import SedgeHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_q (H : KalmiaSide e d j h u q C) (uw : u≤w) (gap : e+4-4*h+8≤w) :
    0<q ∧ q≤2^w := by
  have cap := (kalmia_limit H).2.2
  constructor
  · rcases H with ⟨_,L⟩|⟨_,f,a,_,W⟩
    · have := L.first
      by_contra! no
      rw [show q=0 by omega,mul_zero] at this
      omega
    have := W.oq
    omega
  have up : q^2*2^(4*h)≤(2^w)^2*2^(4*h) := by
    rw [←pow_mul,←pow_add]
    exact cap.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    (Nat.le_of_mul_le_mul_right up (by positivity))

theorem tansy_single (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (gap : 100*(e+4-4*F.cost m+8)<e) : ∀p∈F.leaves,p=m := by
  intro p pm
  by_contra ne
  rcases le_or_gt (2*F.width) e with lo|hi
  · have := (peony_multiple F mm least dvd lo pm ne).2
    omega
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  have := nettle_multiple_height F mm least dvd proper hi pm ne
  omega

theorem tansy_large (distance : 100*elmDistance e (2*j)<e)
    (large : 100≤e) (idx : e=p*v) (low : 3≤p) (near : 2^j<2*d) : 2^v+1<d := by
  have b := (Nat.mul_le_mul_right v low).trans_eq idx.symm
  unfold elmDistance at distance
  have t : 2^(v+2)≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at t
  have pos : 0<2^v := by positivity
  omega

#print axioms tansy_q
#print axioms tansy_single
#print axioms tansy_large

end FiveSeedForest
