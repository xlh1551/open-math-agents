import FritillariaValue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem gy_small (R : DrBad e d u g k q N w r m A C a b T p t J h) (gt : 1<z) (cap : z≤2^p)
    (eq : T=z^(2*N+1)) (hd : D=min J (A+C-m)) : z^(2*N)<2^D := by
  have fit := (dr_center R rfl).2.2
  have top := (ecm_size R fit).1
  rw [eq] at top
  have aux := (Nat.pow_lt_pow_right gt (Nat.lt_succ_self (2*N))).trans top
  have cost := R.cost
  have pp := R.pos
  have cmp : z^(2*N)<2^J := by
    apply (Nat.pow_le_pow_left cap (2*N)).trans_lt
    rw [←pow_mul,mul_comm p (2*N),mul_assoc]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rcases le_total J (A+C-m) with h|h
  · rwa [hd,min_eq_left h]
  rwa [hd,min_eq_right h]

theorem gy_inverse (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u)
    (im : i≤m) : a*d^N ≡ 1 [MOD 2^i] := by
  have link := R.term.raw.link
  rw [mul_comm a b] at link
  have half := R.term.half
  exact ecm_product (fr_right R hw).2 link (by omega) im

theorem gy_cut (R : DrBad e d u g k q N w r m A C a b T p t J h) (gt : 1<z) (cap : z≤2^p)
    (hw : w+m=u) (hv : v=u-2*m) (eq : T=z^(2*N+1)) (dm : d ≡ z [MOD 2^v]) :
    4*v<u ∧ 1<a*z^N ∧ a*z^N ≡ 1 [MOD 2^v] := by
  let D := min J (A+C-m)
  let i := min v m
  have im : i≤m := min_le_right _ _
  have iv : i≤v := min_le_left _ _
  have low : 1<a*z^N := by
    have ng := (ce_many R.bad R.sweet R.term R.form R.wu).1
    exact (Nat.one_lt_pow (by omega : N≠0) gt).trans_le
      (Nat.le_mul_of_pos_left _ R.term.raw.ap)
  have md : a*z^N ≡ 1 [MOD 2^i] :=
    (((dm.of_dvd (pow_dvd_pow 2 iv)).pow N).symm.mul_left a).trans (gy_inverse R hw im)
  have big : 2^i<a*z^N := by
    have dv := (Nat.modEq_iff_dvd' low.le).mp md.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt low) dv
    omega
  have more : 2*i<2*A+D := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [mul_comm 2 i,pow_mul,pow_add,mul_comm 2 A,pow_mul]
    refine (Nat.pow_lt_pow_left big (by decide : (2:ℕ)≠0)).trans ?_
    rw [mul_pow,←pow_mul z,mul_comm N 2]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left R.term.xa.le 2)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (gy_small R gt cap eq rfl) (by positivity))
  have mid := (dr_center R rfl).1
  obtain ⟨_,jg,slim,tm⟩ := dr_balance R rfl
  have val := (fr_right R hw).1
  have sm := R.term.small
  have prec := R.precision
  have lo := R.low
  have half := R.term.half
  have cut : 4*v<u := by unfold i D at more;omega
  have lt : v≤m := by omega
  rw [show i=v from min_eq_left lt] at md
  exact ⟨cut,low,md⟩

theorem gy_linear (dv : 2^v∣x) (iv : i≤v+v) (n : ℕ) :
    (1+x)^n ≡ 1+n*x [MOD 2^i] := by
  have xx : x^2 ≡ 0 [MOD 2^i] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply (pow_dvd_pow 2 iv).trans
    rw [pow_add,pow_two]
    exact Nat.mul_dvd_mul dv dv
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1+n*x)*(1+x)=1+(n+1)*x+n*x^2 by ring]
    simpa only [mul_zero,add_zero] using (xx.mul_left n).add_left (1+(n+1)*x)

theorem gy_transfer (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u)
    (hv : v=u-2*m) (eq : T=z^(2*N+1)) (im : i≤m) (iv : i≤v+v) :
    (a*z^N)^(2*N+1) ≡ 1+N*(2^v*a^4) [MOD 2^i] := by
  have inv := gy_inverse R hw im
  have half := R.term.half
  have norm := fr_norm R hw hv (show i≤w by omega)
  rw [eq] at norm
  have pair : z^(2*N+1)*a^2 ≡ d*(1+2^v*a^4) [MOD 2^i] := by
    refine (norm.mul_right _).trans ?_
    rw [show (2^v*(d*a^2)+d^(2*N+1))*a^2=d*((a*d^N)^2+2^v*a^4) by
      rw [pow_succ d (2*N),mul_comm 2 N,pow_mul d N 2];ring]
    simpa only [one_pow] using ((inv.pow 2).add_right (2^v*a^4)).mul_left d
  have lin := gy_linear (dvd_mul_right (2^v) (a^4)) iv N
  rw [show (a*z^N)^(2*N+1)=a*(z^(2*N+1)*a^2)^N by
    rw [mul_pow,mul_pow,←pow_mul z,←pow_mul z,←pow_mul a,mul_comm N (2*N+1),pow_succ a];ring]
  refine ((pair.pow N).mul_left a).trans ?_
  rw [mul_pow,←mul_assoc]
  simpa only [one_mul] using inv.mul lin

theorem gy_identity (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u)
    (hv : v=u-2*m) (eq : T=z^(2*N+1)) (im : i≤m) (iv : i≤v+v)
    (low : 1<a*z^N) (md : a*z^N ≡ 1 [MOD 2^v]) :
    (2*N+1)*z^(4*N)*(a*z^N-1) ≡ N*2^v [MOD 2^i] := by
  have lin := gy_linear ((Nat.modEq_iff_dvd' low.le).mp md.symm) iv (2*N+1)
  rw [Nat.add_sub_of_le low.le] at lin
  have hit := Nat.ModEq.add_left_cancel' 1 (lin.symm.trans (gy_transfer R hw hv eq im iv))
  have more := hit.mul_right (z^(4*N))
  rw [mul_right_comm (2*N+1),show N*(2^v*a^4)*z^(4*N)=N*(2^v*(a*z^N)^4) by
    rw [mul_pow (a),←pow_mul z,mul_comm N 4];ring] at more
  have last := ((md.pow 4).mul_left' (2^v)).of_dvd (by
    rw [←pow_add];exact pow_dvd_pow 2 iv : 2^i∣2^v*2^v)
  rw [one_pow,mul_one] at last
  exact more.trans (last.mul_left N)

#print axioms gy_small
#print axioms gy_inverse
#print axioms gy_cut
#print axioms gy_linear
#print axioms gy_transfer
#print axioms gy_identity

end FiveSeedForest
