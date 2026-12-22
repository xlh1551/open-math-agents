import DrabaCentral

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem ecm_product (rev : 2^w∣a+d^N) (link : 1+a*b=2^m*T)
    (iw : i≤w) (im : i≤m) : b*d^N ≡ 1 [MOD 2^i] := by
  have hit : a+d^N ≡ 0 [MOD 2^i] := Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 2 iw).trans rev)
  have other : 1+a*b ≡ 0 [MOD 2^i] := by
    rw [link]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 im) _)
  have eq : b*(a+d^N) ≡ 1+a*b [MOD 2^i] := (hit.mul_left b).trans (by rw [mul_zero];exact other.symm)
  rw [mul_add,mul_comm b a,add_comm 1] at eq
  exact Nat.ModEq.add_left_cancel' _ eq

theorem ecm_square (div : 2^w∣b+d^N) : b^2 ≡ (d^N)^2 [MOD 2^w] := by
  have aux := Nat.modEq_zero_iff_dvd.mpr div
  have left := aux.mul_right b
  have right := aux.mul_right (d^N)
  rw [zero_mul] at left right
  have eq := left.trans right.symm
  rw [add_mul,add_mul,mul_comm (d^N) b,add_comm (b*b)] at eq
  rw [pow_two,pow_two]
  exact Nat.ModEq.add_left_cancel' _ eq

theorem ecm_mod (R : DrBad e d u g k q N w r m A C a b T p t J h) (iv : i≤u-2*m) (im : i≤m) :
    T*d^(2*N) ≡ d [MOD 2^i] ∨ (w+m=u ∧ T ≡ d^(2*N+1) [MOD 2^i]) := by
  have norm := sd_norm R.term.raw (iris_inverse R.sweet.lower) iv
  have half := R.term.half
  rcases R.term.side with ⟨hw,_,rev⟩|⟨hw,_,rev⟩
  · have eq := (ecm_product rev R.term.raw.link (show i≤w by omega) im).pow 2
    rw [mul_pow,one_pow,←pow_mul,mul_comm N 2] at eq
    left
    refine (norm.mul_right _).trans ?_
    rw [mul_assoc]
    simpa only [mul_one] using eq.mul_left d
  refine .inr ⟨hw,norm.trans ?_⟩
  rw [pow_succ d (2*N),mul_comm 2 N,pow_mul d N 2,mul_comm _ d]
  exact ((ecm_square rev).of_dvd (pow_dvd_pow 2 (by omega : i≤w))).mul_left d

theorem ecm_size (R : DrBad e d u g k q N w r m A C a b T p t J h) (fit : A+C-m+J≤ i) :
    T<2^(A+C-m) ∧ T*2^J<2^i ∧ 2^J<2^i := by
  have low := R.term.small
  have tp := R.term.raw.tp
  have lt : T<2^(A+C-m) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
    rw [←pow_add,Nat.add_sub_of_le low.le]
    exact rd_size R.term
  have top : T*2^J<2^i := by
    apply (Nat.mul_lt_mul_of_pos_right lt (by positivity : 0<2^J)).trans_le
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) fit
  exact ⟨lt,top,(Nat.le_mul_of_pos_left _ tp).trans_lt top⟩

theorem ecm_collapse (R : DrBad e d u g k q N w r m A C a b T p t J h)
    (bp : 0<B) (gt : B<z) (cap : z≤2^p) (res : d*B ≡ z [MOD 2^t]) :
    w+m=u ∧ T*B^(2*N+1)=z^(2*N+1) := by
  let i := min t (u-2*m)
  have fit : A+C-m+J≤ i := (dr_center R rfl).2.2
  have iv : i≤u-2*m := min_le_right _ _
  have it : i≤t := min_le_left _ _
  have tm := (dr_balance R rfl).2.2.2
  have hres := res.of_dvd (pow_dvd_pow 2 it)
  have tp := R.term.raw.tp
  have zp : 0<z := by omega
  have ng := (ce_many R.bad R.sweet R.term R.form R.wu).1
  have cost : (2*N+1)*p=J := by rw [R.cost];ring
  have ztop : z^(2*N+1)≤2^J := by
    rw [←cost,mul_comm (2*N+1) p,pow_mul]
    exact Nat.pow_le_pow_left cap _
  have btop := (Nat.pow_le_pow_left gt.le (2*N+1)).trans ztop
  obtain ⟨_,prod,top⟩ := ecm_size R fit
  rcases ecm_mod R iv (by omega : i≤m) with left|⟨hw,right⟩
  · have aux : T*z^(2*N) ≡ z*B^(2*N-1) [MOD 2^i] := by
      refine ((hres.pow (2*N)).symm.mul_left T).trans ?_
      rw [mul_pow,←mul_assoc]
      refine (left.mul_right _).trans ?_
      rw [show d*B^(2*N)=d*B*B^(2*N-1) by
        rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤2*N)]]
      exact hres.mul_right _
    have zpow := Nat.pow_le_pow_right zp (show 2*N≤2*N+1 by omega)
    have lhs := (Nat.mul_le_mul_left T (zpow.trans ztop)).trans_lt prod
    have more : z*B^(2*N-1)<T*z^(2*N) := by
      apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ tp)
      have cmp := (Nat.pow_lt_pow_iff_left (by omega : 2*N-1≠0)).mpr gt
      have hh := Nat.mul_lt_mul_of_pos_left cmp zp
      rwa [←pow_succ',Nat.sub_add_cancel (by omega : 1≤2*N)] at hh
    exact (more.ne' (Nat.ModEq.eq_of_lt_of_lt aux lhs (more.trans lhs))).elim
  have aux : T*B^(2*N+1) ≡ z^(2*N+1) [MOD 2^i] := (right.mul_right (B^(2*N+1))).trans (by
    rw [←mul_pow]
    exact hres.pow (2*N+1))
  exact ⟨hw,Nat.ModEq.eq_of_lt_of_lt aux ((Nat.mul_le_mul_left T btop).trans_lt prod)
    (ztop.trans_lt top)⟩

theorem ecm_integer (R : DrBad e d u g k q N w r m A C a b T p t J h) (gt : 1<z) (cap : z≤2^p)
    (res : d ≡ z [MOD 2^t]) : w+m=u ∧ T=z^(2*N+1) := by
  simpa only [one_pow,mul_one] using
    ecm_collapse R (by decide : 0<1) gt cap (by simpa only [mul_one] using res)

#print axioms ecm_product
#print axioms ecm_square
#print axioms ecm_mod
#print axioms ecm_size
#print axioms ecm_collapse
#print axioms ecm_integer

end FiveSeedForest
