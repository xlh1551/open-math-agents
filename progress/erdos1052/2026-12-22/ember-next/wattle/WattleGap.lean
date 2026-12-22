import WattleBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wattle_gap (H : PeonyLower e d a h u q) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉wattleBand M t) (room : 2*t<M) (legal : WattlePath d)
    (low : 2*q≤2^u) (cap : q*2^(2*h)<2^(a+u+3))
    (up : 0<u) (fail : e+15<4*h+Nat.log 2 e) :
    2^t≤q ∧ 4*h+2*t≤e+u+4 ∧ 2*t+4≤u+Nat.log 2 M := by
  obtain ⟨f,df⟩ := H.dvd
  have split := H.split
  have c : e=a+(a+u) := by omega
  have lim : 2^t≤q := by
    apply wattle_large lo hi away room ((mul_comm f d).trans df.symm) c
      (by omega) H.big H.below legal
    · rw [Nat.add_sub_cancel_left,show elmDistance d (2^a)=2^a-d by
        have := H.below;unfold elmDistance;omega]
      exact H.first
    rwa [Nat.add_sub_cancel_left]
  have bound := (Nat.mul_le_mul_right (2^(2*h)) lim).trans_lt cap
  rw [←pow_add] at bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  have := violet_log (by omega) hi
  exact ⟨lim,by omega,by omega⟩

#print axioms wattle_gap

end FiveSeedForest
