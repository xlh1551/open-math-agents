import EndiveSixteen

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_gain (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (nine : t=9) (pair : (q-1)/2^(m-8)=241 ∨ (q-1)/2^(m-8)=248) :
    Nat.log 2 e+16≤2*m := by
  have lg := H.large
  have ux := H.ux
  have sc := H.scale
  have off := H.offset
  have gap := H.gap
  have rm := H.room
  have grade := H.grade
  have K : KalmiaSide e d j h u q (2^u) := Or.inr ⟨rfl,f,x,ux,H.main⟩
  have md := (nerine_partner K pp op fac (by omega) dv).1
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have qm := endive_sixteen H (by omega) nine pair
  have lo := (lantana_bound H.band).1
  have ne : 2^((u+3)/2)+q≠1+2^u+2*2^u := by
    intro eq
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show u+2≤m-2 by omega)
    rw [pow_add] at low
    have : 0<2^u := by positivity
    have qle : q≤1+2^u+2*2^u := (Nat.le_add_left _ _).trans_eq eq
    have qgt : 2^u*4<q := low.trans_lt lo
    clear eq
    omega
  have hi : 2^u%16=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 4≤u))
  have sm : 2^((u+3)/2)%16=0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 4≤(u+3)/2))
  have far := nerine_far (b:=4) op md (by unfold Nat.ModEq;omega) ne
  have small := (nerine_shape (q:=q) H.ou ((u+1)/2) (by have := H.ou;omega)).1
  have pos : 0<2^((u+3)/2) := by positivity
  have hit : 240*p≤q ∨ 80*p≤2^u := by omega
  rcases hit with hq|hu
  · have up := (lantana_bound H.band).2
    rw [Nat.sub_add_cancel (show 2≤m by omega)] at up
    exact nerine_power fac (by omega) (hq.trans up) (by decide : 2^15<240^2)
  have := nerine_power fac (by omega) hu (by decide : 2^12<80^2)
  omega

#print axioms endive_gain

end FiveSeedForest
