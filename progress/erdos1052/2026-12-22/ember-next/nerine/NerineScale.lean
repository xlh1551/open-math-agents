import NerineSingle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_limit (H : KalmiaSide e d j h u q C)
    (sc : 2*k+4*h=e+u) (le : k≤s+4) : 2*q+1<2^(s+11) := by
  have lim : q*2^(2*h)<2^(k+6+2*h) := by
    rcases H with ⟨_,W⟩|⟨_,f,x,ux,W⟩
    · have := W.split
      rw [show k+6+2*h=j+u+6 by omega]
      exact W.limit
    have := W.split
    have := W.lt
    rw [show k+6+2*h=j+6 by omega]
    exact W.limit
  rw [pow_add 2 (k+6)] at lim
  have hi := lt_of_mul_lt_mul_right lim (Nat.zero_le _)
  have step := Nat.pow_le_pow_right (by decide : 0<2) (show k+6+1≤s+11 by omega)
  rw [pow_succ'] at step
  omega

theorem nerine_scale (H : KalmiaSide e d j h u q C) (legal : Ivy (d-1))
    (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j)
    (large : 361≤e) (height : 4*h≤e+1)
    (gap : e+4-4*h≤Nat.log 2 e+10) (width : u≤Nat.log 2 e+3)
    (distance : u=elmDistance e (2*j)) (sc : 2*k+4*h=e+u) :
    u+3≤j ∧ 2^k<q ∧ q≤2^(k+2) := by
  obtain ⟨_,grow⟩ := nerine_growth large
  unfold elmDistance at distance
  have ksmall : k≤Nat.log 2 e+4 := by omega
  have lim := nerine_limit H sc ksmall
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal res near
    (by omega) (by omega) (by omega) lim le_rfl).1
  exact ⟨by omega,lantana_bound band⟩

#print axioms nerine_limit
#print axioms nerine_scale

end FiveSeedForest
