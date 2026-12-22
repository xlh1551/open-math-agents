import RhubarbBelow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rh_gap (D : Waterlily d j h m q) (phase : QmPhase w q)
    (wm : m=w+2) (wp : 3≤w) (oq : q%2=1) :
    36*2^w<(elmDistance (4*q) (9*2^w))^2 := by
  let U := 9*2^(w-2)
  have sc : 4*U=9*2^w := by
    unfold U
    rw [mul_left_comm,show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega)]
  have dv := dvd_pow_self 2 (show w-2≠0 by omega)
  have ne : q≠U := by unfold U;omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · have big : 8≤2^w := Nat.pow_le_pow_right (by decide : 0<2) wp
    exact rh_far big (rh_below D wm (by omega))
  exact rh_above sc gt (rh_avoid D phase wm sc ne)

theorem rh_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) (mp : 5≤m) :
    36*2^(m-2)<(elmDistance (4*q) (9*2^(m-2)))^2 := by
  have D := waterlily_sweet bad H
  have wm : m=m-2+2 := by omega
  obtain ⟨oq,phase⟩ := qm_lower H (by have := D.phase;omega) wm
  exact rh_gap D phase wm (by omega) oq

theorem rh_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) (mp : 5≤m) :
    36*2^(m-2)<(elmDistance (4*q) (9*2^(m-2)))^2 := by
  have wm : m=m-2+2 := by omega
  obtain ⟨oq,phase⟩ := qm_upper H wm
  exact rh_gap (waterlily_upper bad H) phase wm (by omega) oq

#print axioms rh_gap
#print axioms rh_lower
#print axioms rh_upper

end FiveSeedForest
