import RuelliaLocate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_gap (power : 2^(m+2)=(2^b)^2*2^l) (val : 2^l*(s+2)=B^2)
    (lo : 2^b*C≤c) (cn : B=C+1)
    (sq : (c+1)^2<2^(m+2)*(s+2)) :
    ∃ Y : ℕ, c+1+Y=2^b*B ∧ 0<Y ∧ Y<2^b := by
  rw [power,mul_assoc,val,←mul_pow] at sq
  have lt := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp sq
  refine ⟨2^b*B-(c+1),by omega,by omega,?_⟩
  have wp : 0 < 2^b := by positivity
  rw [cn,mul_add,mul_one]
  omega

theorem rll_close (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (start : 2≤k) (len : k+b=m) (power : 2^(m+2)=(2^b)^2*2^l)
    (cn : B=pavC d k+1) (val : 2^l*(rllS d q m m+2)=B^2)
    (size : B≤2^l) (weight : 2^l+1≤2*B) (md : B%15=2 ∨ B%15=4)
    (sz : rllS d q m m%15=0) (zero : pavC d (t/2)=0) : False := by
  have off := H.offset
  have ou := H.ou
  obtain ⟨line,rem⟩ := rll_line bad H tp le_rfl (by omega) zero (by omega : t≤m) le_rfl
  have sq := (rll_sq bad H (by omega) le_rfl line).1
  have base := (qis_block bad H len.le).1
  rw [len] at base
  obtain ⟨Y,gap,pos,small⟩ := rll_gap power val base cn sq
  obtain ⟨s,sm,zp,phase,lo,hi⟩ := rll_pick bad H len gap pos small md start
  let p := jsnTop d (bayWidth d) (bayHeight d) m
  have top : pavC d m+(p+1)=2^(m+1) := pav_sum bad H le_rfl
  rw [pavY,Nat.sub_self,pow_zero,Nat.div_one] at rem
  have y0 := nerine_fifteen H.band.legal
  have cz : pavC d m%15=0 := by omega
  have oq := H.main.oq
  rw [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at line
  have link : q+pavC d m=2^m+rllS d q m m+1 := by omega
  have defct := rll_defect top link power val gap
  have big : 2^(m+2)=2*2^(m+1) := pow_succ' 2 (m+1)
  have limits := rll_limits (p:=p) gap rfl power (by omega) (by omega) size weight small lo hi zp
  have cmp := rll_compare defct zp limits.1 limits.2
  exact rll_beyond bad H sm rfl cz phase cmp.1 cmp.2

theorem rll_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    2^(t/2)*(2^bayWidth d-d)<(2^(t/2+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  apply pav_upper bad H (by omega)
  intro zero
  obtain ⟨a,l,floor,cap,z,nz,len,lp,h⟩ := rll_last bad H tp zero
  let B := pavC d (a+l)+1
  obtain ⟨sq,size,weight,md,sz⟩ := rll_value (B:=B) h lp rfl
  change 2^l*(rllS d q m (2*a+2+l)+2)=B^2 at sq
  change rllS d q m (2*a+2+l)%15=0 at sz
  rw [len] at sq sz
  have power : 2^(m+2)=(2^(a+2))^2*2^l := by
    rw [←pow_mul,←pow_add,show m+2=(a+2)*2+l by omega]
  exact rll_close bad H tp (by omega : 2≤a+l) (by omega) power rfl sq size weight md sz zero

#print axioms rll_gap
#print axioms rll_close
#print axioms rll_cut

end FiveSeedForest
