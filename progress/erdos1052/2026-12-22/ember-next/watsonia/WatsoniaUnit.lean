import VincaCentral

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wt_small (R : TrBad e d u g k q N w r m A C a b T l s) :
    A<l := by
  have far := vn_central R
  have am := (tr_shape R rfl).2.2.2.1
  obtain ⟨lp,_,_,gp,_,_⟩ := tr_base R
  by_cases mp : 3≤m
  · have fit := R.term.far mp far
    have up := R.sweet.odd.pos
    have cmp : 2*A*u<2*l*u := by
      rcases R.term.side with ⟨hw,ha,_⟩|⟨hw,ha,_⟩
      · have hc : 2*A+g+u<3*(A+C) := by omega
        nlinarith only [Nat.mul_lt_mul_of_pos_right hc up,((tr_balance R rfl).1 hw).1,
          Nat.zero_le (m*g)]
      have hc : 2*A+u<3*(A+C)+g := by omega
      nlinarith only [Nat.mul_lt_mul_of_pos_right hc up,((tr_balance R rfl).2 hw).1,
        Nat.mul_le_mul_right g (by omega : 3*m≤u)]
    have := Nat.lt_of_mul_lt_mul_right cmp
    omega
  omega

theorem wt_unit (R : TrBad e d u g k q N w r m A C a b T l s) :
    w+m=u ∧ a=1 := by
  have al := wt_small R
  have am := (tr_shape R rfl).2.2.2.1
  have dm := (dog_order_iff R.sweet.lower.big (A+1)).mpr (by have := R.order;omega)
  have xa := R.term.xa
  have ap := R.term.raw.ap
  have cap : a+1<2^(A+1) := by rw [pow_succ];omega
  rcases sd_signs R.term (by omega : A+1≤m) dm with ⟨_,minus,_⟩|⟨h,_,plus⟩
  · have := Nat.le_of_dvd (by omega : 0<a+1) minus
    omega
  refine ⟨h,?_⟩
  by_contra no
  have := Nat.le_of_dvd (by omega : 0<a-1) plus
  omega

theorem wt_reverse (R : TrBad e d u g k q N w r m A C a b T l s) :
    d^N+2^m*T ≡ 1 [MOD 2^w] ∧ T%2=1 ∧ l≤m := by
  obtain ⟨hw,ha⟩ := wt_unit R
  obtain ⟨lp,_,_,_,_,half⟩ := tr_base R
  have am := (tr_shape R rfl).2.2.2.1
  have dp := R.sweet.lower.big
  have link := R.term.raw.link
  rw [ha,one_mul] at link
  have rev : 2^w∣b+d^N := by
    rcases R.term.side with ⟨eq,_⟩|⟨_,_,h⟩
    · omega
    exact h
  have dm := (dog_order_iff dp 1).mpr (by have := R.order;omega)
  have odd : T ≡ 1 [MOD 2^1] :=
    (sd_match R.term (iris_inverse R.sweet.lower) (by decide) (by omega : 1≤m)
      dm (by decide : 1≤1+1) (by omega)).trans dm
  have parity : T%2=1 := by simpa only [Nat.ModEq,pow_one,Nat.mod_eq_of_lt (show 1<2 by decide)] using odd
  refine ⟨?_,parity,?_⟩
  · rw [←link,show d^N+(1+b)=1+(b+d^N) by omega]
    exact Nat.add_modEq_left_iff.mpr rev
  by_contra! low
  have extra := (dog_order_iff dp (m+1)).mpr (by have := R.order;omega)
  have hit := sd_minus rev (by omega : m+1≤w) extra
  rw [add_comm b,link,pow_succ] at hit
  have ev := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^m) hit)
  omega

theorem wt_upper (R : TrBad e d u g k q N w r m A C a b T l s) :
    u<10*m ∧ A+C<4*m ∧ T<2^(3*m) := by
  have side := (wt_unit R).1
  have lm := (wt_reverse R).2.2
  have half := (tr_base R).2.2.2.2.2
  have one := R.term.one
  have up := R.sweet.odd.pos
  have ha : 4*A+u=2*m+2*(A+C)+g := by
    rcases R.term.side with ⟨h,_⟩|⟨_,h,_⟩
    · omega
    exact h
  have bound := ((tr_balance R rfl).2 side).1
  have top : 3*(A+C)≤u+2*m := by
    apply Nat.le_of_mul_le_mul_right _ up
    nlinarith only [bound,Nat.mul_le_mul_right u lm,
      Nat.mul_le_mul_right g (show 3*m≤2*u by omega)]
  have low : u<10*m := by
    by_contra! no
    nlinarith only [bound,Nat.mul_le_mul_right u lm,congrArg (· *u) ha,
      Nat.mul_le_mul_right g (show 6*m≤u by omega),Nat.mul_le_mul_right u no,
      Nat.mul_le_mul_right u one,up]
  refine ⟨low,by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  rw [←pow_add]
  exact (rd_size R.term).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem wt_lower (R : TrBad e d u g k q N w r m A C a b T l s) :
    2^m<T ∧ 6*m<u+g := by
  have ha := (wt_unit R).2
  have lm := (wt_reverse R).2.2
  have lp := (tr_base R).1
  have mp : 3≤m := by omega
  have H := R.sweet.lower
  have eq : 2^u*elmDistance d (2^bayWidth d)^2+1=d*q := by
    rw [show elmDistance d (2^bayWidth d)=2^bayWidth d-d by
      unfold elmDistance;have := H.below;omega]
    exact H.first
  have oq := acacia_odd eq R.sweet.odd.pos
  have ht := iris_obstruction R.term.raw R.sweet.legal (by have := H.big;omega)
    oq (iris_inverse H) mp (vn_central R)
  rw [ha,one_pow,mul_one] at ht
  have expr := iris_expansion R.term.raw
  rw [ha,one_pow,mul_one,one_pow,mul_one,show 2^(2*m)=(2^m)^2 by
    rw [mul_comm 2 m,pow_mul]] at expr
  have low : (2^m)^3<q := by
    have cap : 2≤2^m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤m)
    have step : (2^m)^3+2*2^m≤(2^m)^2*T := by
      nlinarith only [Nat.mul_le_mul_left ((2^m)^2) (show 2^m+1≤T from ht),
        Nat.mul_le_mul_right (2^m) cap]
    by_contra! no
    nlinarith only [expr,Nat.mul_le_mul_right T step,Nat.mul_le_mul_right T no,
      Nat.zero_le (2^(u-2*m))]
  rw [←pow_mul] at low
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans R.sweet.upper)
  have := R.sweet.scale
  exact ⟨ht,by omega⟩

#print axioms wt_small
#print axioms wt_unit
#print axioms wt_reverse
#print axioms wt_upper
#print axioms wt_lower

end FiveSeedForest
