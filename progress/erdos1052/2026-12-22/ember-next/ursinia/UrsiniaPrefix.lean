import UrsiniaSeven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_prefix (bad : PoppyBad e d) (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (lo : u<2*w) (ap : 0<A) (size : A≤2^p) (cap : 4*p+g≤u) :
    ∃ k, 7≤k ∧ k≤p ∧ A≤2^k ∧ 121*2^k<128*A := by
  obtain ⟨large,l,z,lp,lt,_,_,_,_,_,_⟩ := thistle_data H T cap lo ap size
  let k := Nat.log 2 (A-1)+1
  have nz : A-1≠0 := by omega
  have lead : 2^k<2*A := by
    have := Nat.pow_log_le_self 2 nz
    unfold k
    rw [pow_succ]
    omega
  have up : A≤2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) (A-1)
    unfold k
    omega
  have kp : k≤p := Nat.log_lt_of_lt_pow nz (by omega : A-1<2^p)
  have wn := T.width
  have gp := H.gap
  have split := T.split
  have mod8 : 8∣2^n*X := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤n)) _
  have first : 121≤A := by
    have := H.eight
    have := T.phase
    omega
  have high : 7≤k := by
    by_contra! small
    have bd := Nat.pow_le_pow_right (by decide : 0<2) (show k≤6 by omega)
    norm_num at bd
    omega
  obtain ⟨b,hb⟩ := pow_dvd_pow 2 (show k+9≤n by omega)
  rw [pow_add] at hb
  let B := 2^9*b*X
  have bits : d-1=A-1+2^k*B := by
    rw [split,hb,show 2^k*2^9*b*X=2^k*B by unfold B;ring]
    omega
  have dv : 2^9∣B := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨k,high,kp,up,ursinia_seven bad H.legal bits dv lead up ap high⟩

#print axioms ursinia_prefix

end FiveSeedForest
