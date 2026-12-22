import ToreniaGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem un_center (R : TrBad e d u g k q N w r m A C a b T l s)
    (mid : u≤3*m+2) :
    l<m ∧ u-2*m≤l ∧ 3*(A+C)≤u+2*l := by
  obtain ⟨lp,top,sp,gp,cap,half⟩ := tr_base R
  have big := (tr_growth R).1
  have up := R.sweet.odd.pos
  have lm : l<m := by omega
  have bound : 3*(A+C)≤u+2*l := by
    by_contra! no
    have too := Nat.mul_le_mul_right u (show u+2*l+1≤3*(A+C) from no)
    rcases R.term.side with ⟨h,_⟩|⟨h,_⟩
    · have loss := Nat.mul_le_mul_right g mid
      nlinarith only [too,loss,R.large,((tr_balance R rfl).1 h).1]
    have loss := Nat.mul_le_mul_right g (by omega : 3*m≤2*u)
    nlinarith only [too,loss,up,((tr_balance R rfl).2 h).1]
  refine ⟨lm,?_,bound⟩
  by_contra! lv
  have gain := (sd_gain R.term (iris_inverse R.sweet.lower) R.sweet.lower.big
    R.order (by omega) lm.le lv).1
  omega

theorem un_one (R : TrBad e d u g k q N w r m A C a b T l s)
    (mid : u≤3*m+2) : T=1 := by
  obtain ⟨lp,_,_,_,_,half⟩ := tr_base R
  obtain ⟨lm,vl,_⟩ := un_center R mid
  have dm := (dog_order_iff R.sweet.lower.big l).mpr R.order.le
  have one : T ≡ 1 [MOD 2^(u-2*m)] :=
    (sd_match R.term (iris_inverse R.sweet.lower) (by omega) lm.le dm
      (by omega) le_rfl).trans (dm.of_dvd (pow_dvd_pow 2 vl))
  have tp := R.term.raw.tp
  have small : T<2^(u-2*m) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
    rw [←pow_add]
    have := (tr_shape R rfl).2.1
    exact (rd_size R.term).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.ModEq.eq_of_lt_of_lt one small (by omega)

theorem un_value (R : TrBad e d u g k q N w r m A C a b T l s)
    (mid : u≤3*m+2) : u=2*m+l := by
  obtain ⟨lp,_,_,_,_,half⟩ := tr_base R
  obtain ⟨lm,vl,_⟩ := un_center R mid
  have dm := (dog_order_iff R.sweet.lower.big l).mpr R.order.le
  let v := u-2*m
  by_contra no
  have fit : v+1≤l := by unfold v;omega
  have cmp := pow_dvd_pow 2 fit
  have inv := (iris_inverse R.sweet.lower).of_dvd
    (pow_dvd_pow 2 (by unfold v;omega : v+1≤u))
  have qi : q ≡ 1 [MOD 2^(v+1)] := by
    have aux := (dm.of_dvd cmp).mul_left q
    rw [mul_one] at aux
    exact aux.symm.trans inv
  have sq := sd_lift R.term (by omega) lm.le dm
  have dv := pow_dvd_pow 2 (show v+1≤l+1 by omega)
  have eq := R.term.raw.norm
  rw [un_one R mid,mul_one] at eq
  have step : q ≡ 2^v+1 [MOD 2^(v+1)] := by
    rw [eq]
    simpa only [mul_one] using ((sq.1.of_dvd dv).mul_left (2^v)).add (sq.2.of_dvd dv)
  have bad := Nat.add_modEq_right_iff.mp (step.symm.trans qi)
  have le := Nat.le_of_dvd (by positivity : 0<2^v) bad
  rw [pow_succ] at le
  have : 0<2^v := by positivity
  omega

theorem un_scale (R : TrBad e d u g k q N w r m A C a b T l s)
    (mid : u≤3*m+2) :
    6*s<l ∧ A+s+4≤min (2*l) m ∧ l+s+4≤min (2*l) m ∧ 0<N ∧ N≤2^s := by
  obtain ⟨lp,top,sp,gp,cap,half⟩ := tr_base R
  obtain ⟨lm,vl,bound⟩ := un_center R mid
  obtain ⟨big,_,np⟩ := tr_growth R
  have hu := un_value R mid
  have small := R.term.small
  have pos : 0<N := by
    by_contra! no
    have tot := R.term.total
    rw [show N=0 by omega,zero_mul] at tot
    omega
  have low : 6*s<l := by omega
  have ab : 12*A≤2*u+l+3*g := by
    rcases R.term.side with ⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
  omega

theorem un_room (Afit : A+s+4≤ i) (lfit : l+s+4≤ i)
    (np : N≤2^s) (xa : a<2^A) (le : L≤3*N) :
    L*(a+1)+N*2^l<2^i := by
  have bounds : 16*(2^s*2^A)≤2^i ∧ 16*(2^s*2^l)≤2^i := by
    rw [←pow_add,←pow_add,show (16:ℕ)=2^4 by decide,←pow_add,←pow_add]
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
      Nat.pow_le_pow_right (by decide) (by omega)⟩
  have est := Nat.mul_le_mul (show L≤3*2^s by omega) (show a+1≤2^A from xa)
  nlinarith only [bounds.1,bounds.2,est,Nat.mul_le_mul_right (2^l) np,
    show 0<2^i by positivity]

#print axioms un_center
#print axioms un_one
#print axioms un_value
#print axioms un_scale
#print axioms un_room

end FiveSeedForest
