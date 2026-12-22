import GladiolusPosition

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_boundary (H : Sweetpea e d j h u g m q)
    (band : LantanaBand d j (j-h) (2^j-d) (m-2) q)
    (val : q=2^u+2+a) (edge : m=u+2)
    (small : a<2^l) (big : 2^l≤2*a) (le : l≤m) (length : l%4=(m+1)%4) : False := by
  let v := m-l
  have v3 : v%4=3 := by unfold v;omega
  have room : v+1≤j-h := by
    have sc := H.scale
    have gr := H.grade
    have sp := H.lower.split
    have jr := H.room
    have hh := H.lower.high
    have ou := Nat.odd_iff.mp H.odd
    have lp : 0<l := by by_contra! no;rw [show l=0 by omega,pow_zero] at small big;omega
    unfold v
    omega
  have base : 2^u=2^l*2^(v-2) := by rw [←pow_add,show l+(v-2)=u by unfold v at *;omega]
  have bd := band.below
  have ab := band.above
  rw [show m-2=u by omega,val] at bd ab
  obtain ⟨lo,hi⟩ := glad_ratio (by positivity) band.low band.high small big base bd ab
  have pw : 8*2^(v-2)=2^(v+1) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(v-2)=v+1 by omega]
  rw [pw] at hi
  exact glad_position band v3 room lo hi

theorem glad_high (H : Sweetpea e d j h u g m q) (oh : h%2=1)
    (band : LantanaBand d j (j-h) (2^j-d) (m-2) q)
    (_gt : 2^u+1<q) (val : q=2^u+2+a) (eq : d+a=2^L*Y) (odd : Odd Y) : L<m := by
  by_contra! ge
  have qm := H.upper
  obtain ⟨phase,oq,_,_⟩ := glad_phase H oh
  have eb := dvd_pow_self 2 H.odd.pos.ne'
  have ap : 0<a := by omega
  let i := Nat.log 2 a
  have sm : 2^i≤a := Nat.pow_log_le_self 2 ap.ne'
  have big : a<2^(i+1) := Nat.lt_pow_succ_log_self (by decide) a
  have aq : a≤q := by rw [val];exact Nat.le_add_left _ _
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (sm.trans_lt (aq.trans_lt qm))
  have small : a<2^L := (aq.trans_lt qm).trans_le (Nat.pow_le_pow_right (by decide) ge)
  obtain ⟨jm,lm⟩ := glad_cycle H oh val eq odd small
  have run := ursinia_run H.legal H.lower.big.le sm big eq odd (by omega)
  have um := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^u<2^m by omega)
  by_cases edge : m=u+2
  · exact glad_boundary H band val edge big (by rw [pow_succ];omega) le (by omega)
  have a1 := Nat.pow_le_pow_right (by decide : 0<2) (show u+6≤m by omega)
  have a2 := Nat.pow_le_pow_right (by decide : 0<2) (show i+1+3≤m by omega)
  rw [pow_add _ _ 6] at a1
  rw [pow_add _ _ 3] at a2
  have dn := bell_quotient H
  omega

#print axioms glad_boundary
#print axioms glad_high

end FiveSeedForest
