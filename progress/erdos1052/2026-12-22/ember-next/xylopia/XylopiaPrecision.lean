import WatsoniaUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem xy_size (R : TrBad e d u g k q N w r m A C a b T l s)
    (log : B=s/2) :
    0<N ∧ N≤2^B ∧ 7*B+13≤m ∧ 4*(m-B)≤u-2*m := by
  obtain ⟨_,_,sp,gp,cap,half⟩ := tr_base R
  have up := R.sweet.odd.pos
  have big := (tr_growth R).1
  have hw := (wt_unit R).1
  have um := (wt_upper R).1
  have mu := (wt_lower R).2
  have low := R.term.lower
  have np : 0<N := by
    by_contra! no
    have h := R.term.total
    rw [show N=0 by omega,zero_mul] at h
    have := R.term.one
    omega
  have top : 2*(A+C)<u := by
    have ineq := ((tr_balance R rfl).2 hw).2
    have cmp : 2*(A+C)*u<u*u := by nlinarith only [ineq,Nat.mul_le_mul_right g half.le]
    exact Nat.lt_of_mul_lt_mul_right cmp
  have h : 8*N^2<e := by
    nlinarith only [R.form,Nat.mul_lt_mul_of_pos_right (show 4*N<u by omega) np,
      show u<2*w by omega]
  have hb : 2^(s+1)≤4*(2^B)^2 := by
    rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  rw [←R.scale] at le
  have ns : N^2≤(2^B)^2 := by omega
  exact ⟨np,(Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp ns,by omega,by omega⟩

theorem xy_lift (dp : 1<d) (eight : d%8=1) (np : 0<N) (nb : N≤2^B)
    (mp : 0<m) (root : d^N ≡ 1 [MOD 2^m]) : 2^(m-B)∣d-1 := by
  have a : padicValNat 2 (d+1)≤1 := by
    by_contra! no
    have dv := (padicValNat_dvd_iff_le (by omega : d+1≠0)).mpr (show 2≤padicValNat 2 (d+1) by omega)
    norm_num at dv
    omega
  have b : padicValNat 2 (2*N)≤B+1 := by
    have dv : 2^padicValNat 2 (2*N)∣2*N := (padicValNat_dvd_iff_le (by omega : 2*N≠0)).mpr le_rfl
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]
    have := Nat.le_of_dvd (by omega : 0<2*N) dv
    omega
  have big := Nat.one_lt_pow np.ne' dp
  have sign := (Nat.modEq_iff_dvd' big.le).mp root.symm
  have double := sd_square (by omega : 0<d^N) mp (Or.inr sign)
  rw [←pow_mul,mul_comm N] at double
  have val := (dog_order_iff (Nat.one_lt_pow (by omega : 2*N≠0) dp) (m+1)).mp double
  have lte := padicValNat.pow_two_sub_one dp (by omega) (show 2*N≠0 by omega) (even_two_mul N)
  exact (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr (by omega)

theorem xy_precision (R : TrBad e d u g k q N w r m A C a b T l s)
    (log : B=s/2) (cut : P=2^(m-B)) :
    P∣d-1 ∧ P∣2^m ∧ d^N+2^m*T ≡ 1 [MOD P^4] ∧ T ≡ d^(2*N+1) [MOD P^4] := by
  obtain ⟨np,nb,mp,fit⟩ := xy_size R log
  have hw := (wt_unit R).1
  have half := R.term.half
  have rev := (wt_reverse R).1
  have root : d^N ≡ 1 [MOD 2^m] := by
    have aux : d^N+2^m*T ≡ d^N [MOD 2^m] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    exact aux.symm.trans (rev.of_dvd (pow_dvd_pow 2 (by omega)))
  have lift := xy_lift R.sweet.lower.big R.sweet.eight np nb (by omega : 0<m) root
  subst P
  rw [←pow_mul,mul_comm (m-B) 4]
  have fw : 4*(m-B)≤w := by omega
  refine ⟨lift,pow_dvd_pow 2 (by omega),rev.of_dvd (pow_dvd_pow 2 fw),?_⟩
  have div : 2^w∣b+d^N := by
    have lt := (tr_base R).2.2.2.2.2
    rcases R.term.side with ⟨h,_⟩|⟨_,_,h⟩
    · omega
    exact h
  have sq : b^2 ≡ (d^N)^2 [MOD 2^w] := by
    have aux := Nat.modEq_zero_iff_dvd.mpr div
    have left := aux.mul_right b
    have right := aux.mul_right (d^N)
    rw [zero_mul] at left right
    have eq := left.trans right.symm
    rw [add_mul,add_mul,mul_comm (d^N) b,add_comm (b*b)] at eq
    rw [pow_two,pow_two]
    exact Nat.ModEq.add_left_cancel' _ eq
  refine (sd_norm R.term.raw (iris_inverse R.sweet.lower) fit).trans ?_
  rw [pow_succ d (2*N),mul_comm 2 N,pow_mul d N 2,mul_comm _ d]
  exact (sq.of_dvd (pow_dvd_pow 2 fw)).mul_left d

#print axioms xy_size
#print axioms xy_lift
#print axioms xy_precision

end FiveSeedForest
