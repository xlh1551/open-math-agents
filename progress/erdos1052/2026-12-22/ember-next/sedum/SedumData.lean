import ResedaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sd_minus (rev : 2^w∣a+d^N) (tw : t≤w) (dm : d ≡ 1 [MOD 2^t]) :
    2^t∣a+1 := by
  have hit : a+d^N ≡ 0 [MOD 2^t] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 2 tw).trans rev)
  apply Nat.modEq_zero_iff_dvd.mp
  have aux := (dm.pow N).add_left a
  rw [one_pow] at aux
  exact aux.symm.trans hit

theorem sd_plus (minus : 2^t∣a+1) (link : 2^t∣1+a*b) :
    2^t∣b-1 := by
  have dvd := Nat.dvd_sub (dvd_mul_of_dvd_left minus b) link
  rw [add_mul,one_mul,add_comm 1,Nat.add_sub_add_left] at dvd
  exact dvd

theorem sd_signs (H : RdTerminal d u g q N w r m A C a b T)
    (tm : t≤m) (dm : d ≡ 1 [MOD 2^t]) :
    (w=m ∧ 2^t∣a+1 ∧ 2^t∣b-1) ∨ (w+m=u ∧ 2^t∣b+1 ∧ 2^t∣a-1) := by
  have link : 2^t∣1+a*b := by rw [H.raw.link];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 tm) _
  have half := H.half
  rcases H.side with ⟨eq,_,rev⟩|⟨eq,_,rev⟩
  · have minus := sd_minus rev (by omega : t≤w) dm
    exact .inl ⟨eq,minus,sd_plus minus link⟩
  have minus := sd_minus rev (by omega : t≤w) dm
  rw [mul_comm a] at link
  exact .inr ⟨eq,minus,sd_plus minus link⟩

theorem sd_square (bp : 0<b) (tp : 0<t) (sign : 2^t∣b+1 ∨ 2^t∣b-1) :
    b^2 ≡ 1 [MOD 2^(t+1)] := by
  have dv : 2∣2^t := dvd_pow_self 2 tp.ne'
  have fac : b^2-1=(b+1)*(b-1) := by
    rw [pow_two,Nat.mul_sub,mul_one,add_mul,one_mul]
    omega
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (show 1≤b^2 by exact Nat.succ_le_of_lt (by positivity))).mpr
  rw [fac,pow_succ]
  rcases sign with plus|minus
  · have := dv.trans plus
    exact Nat.mul_dvd_mul plus (by omega)
  have := dv.trans minus
  rw [mul_comm (2^t)]
  exact Nat.mul_dvd_mul (by omega) minus

theorem sd_lift (H : RdTerminal d u g q N w r m A C a b T)
    (tp : 0<t) (tm : t≤m) (dm : d ≡ 1 [MOD 2^t]) :
    a^2 ≡ 1 [MOD 2^(t+1)] ∧ b^2 ≡ 1 [MOD 2^(t+1)] := by
  rcases sd_signs H tm dm with ⟨_,aa,bb⟩|⟨_,bb,aa⟩
  · exact ⟨sd_square H.raw.ap tp (.inl aa),sd_square H.raw.bp tp (.inr bb)⟩
  exact ⟨sd_square H.raw.ap tp (.inr aa),sd_square H.raw.bp tp (.inl bb)⟩

theorem sd_norm (H : IrisTerminal u q m a b T) (inv : q*d ≡ 1 [MOD 2^u])
    (fit : i≤u-2*m) : T ≡ d*b^2 [MOD 2^i] := by
  have pre := (inv.of_dvd (pow_dvd_pow 2 (by omega : i≤u))).mul_right T
  have zero : 2^(u-2*m)*a^2 ≡ 0 [MOD 2^i] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 fit) _)
  rw [one_mul,mul_comm q,mul_assoc,H.norm] at pre
  exact pre.symm.trans (by simpa only [zero_add] using (zero.add_right (b^2)).mul_left d)

theorem sd_match (H : RdTerminal d u g q N w r m A C a b T)
    (inv : q*d ≡ 1 [MOD 2^u]) (tp : 0<t) (tm : t≤m)
    (dm : d ≡ 1 [MOD 2^t]) (ti : i≤t+1) (iv : i≤u-2*m) :
    T ≡ d [MOD 2^i] := by
  have sq := (sd_lift H tp tm dm).2.of_dvd (pow_dvd_pow 2 ti)
  exact (sd_norm H.raw inv iv).trans (by simpa only [mul_one] using sq.mul_left d)

theorem sd_value (H : RdTerminal d u g q N w r m A C a b T)
    (inv : q*d ≡ 1 [MOD 2^u]) (dp : 1<d) (val : l=padicValNat 2 (d-1))
    (lp : 0<l) (lm : l≤m) (lv : l<u-2*m) :
    2^l<T ∧ padicValNat 2 (T-1)=l := by
  have dm := (dog_order_iff dp l).mpr val.le
  have md := sd_match H inv lp lm dm le_rfl (show l+1≤u-2*m by omega)
  have off : ¬T ≡ 1 [MOD 2^(l+1)] := by
    intro ok
    have := (dog_order_iff dp _).mp (md.symm.trans ok)
    omega
  have tp := H.raw.tp
  have big : 1<T := by
    by_contra! small
    apply off
    rw [show T=1 by omega]
  have low := (md.of_dvd (pow_dvd_pow 2 (show l≤l+1 by omega))).trans dm
  have dv := (Nat.modEq_iff_dvd' big.le).mp low.symm
  have pp := Nat.le_of_dvd (by omega : 0<T-1) dv
  rw [dog_order_iff big] at low off
  omega

theorem sd_gain (H : RdTerminal d u g q N w r m A C a b T)
    (inv : q*d ≡ 1 [MOD 2^u]) (dp : 1<d) (val : l=padicValNat 2 (d-1))
    (lp : 0<l) (lm : l≤m) (lv : l<u-2*m) :
    l+m<A+C ∧ l+m+2*r<N*g := by
  have gt := (sd_value H inv dp val lp lm lv).1
  have fit : l+m<A+C := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [add_comm l,pow_add]
    exact (Nat.mul_lt_mul_of_pos_left gt (by positivity)).trans (rd_size H)
  have := H.total
  omega

theorem sd_order (H : Sweetpea e d j h u g k q)
    (val : l=padicValNat 2 (d-1)) : 3≤l := by
  have eight : d ≡ 1 [MOD 2^3] := H.eight
  have := (dog_order_iff H.lower.big 3).mp eight
  omega

variable {P Q : ℕ}

theorem sd_data (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (cut : w=bayWidth d%u) (half : m=min w (u-w))
    (val : l=padicValNat 2 (d-1)) (lm : l≤m) (lv : l<u-2*m) :
    l+m+2*r<(bayWidth d/u+1)*g ∧
      2*u*(l+m+2*r)+2*w*g<(e+u)*g := by
  obtain ⟨y,A,C,a,b,T,h⟩ := rd_data bad H weight qp saving
  rw [←cut] at h
  have eq : y=m := by
    have hy := h.half
    rcases h.side with ⟨hw,_⟩|⟨hw,_⟩ <;> omega
  subst y
  have lp := sd_order H val
  have bound := (sd_gain h (iris_inverse H.lower) H.lower.big val (by omega) lm lv).2
  have form : 2*u*(bayWidth d/u+1)+2*w=e+u := by
    rw [cut,mul_assoc,mul_add,mul_one]
    have := H.lower.split
    have := Nat.mod_add_div (bayWidth d) u
    omega
  refine ⟨bound,?_⟩
  rw [←form,add_mul,mul_assoc]
  have up := H.odd.pos
  nlinarith only [Nat.mul_lt_mul_of_pos_left bound (by positivity : 0<2*u)]

theorem sd_region (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (cut : w=bayWidth d%u) (half : m=min w (u-w))
    (val : l=padicValNat 2 (d-1)) (region : u+g≤4*min m (u-2*m)) :
    2*u*(l+m)+2*w*g<(e+u)*g := by
  have dp := H.lower.big
  have hit : 2^l∣d-1 := (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr val.le
  have low := glad_bound bad H hit
  have sc := H.scale
  have result := sd_data (P:=1) (Q:=1) (r:=0) bad H (.inl (by simpa using H.upper.le))
    (by decide) (by simp) cut half val (by omega) (by omega)
  simpa using result.2

#print axioms sd_minus
#print axioms sd_plus
#print axioms sd_signs
#print axioms sd_square
#print axioms sd_lift
#print axioms sd_norm
#print axioms sd_match
#print axioms sd_value
#print axioms sd_gain
#print axioms sd_order
#print axioms sd_data
#print axioms sd_region

end FiveSeedForest
