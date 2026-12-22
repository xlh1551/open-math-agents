import GypsophilaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem hp_scale (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u)
    (log : s=Nat.log 2 e) (hb : B=s/2) :
    19≤s ∧ g+12≤s ∧ 45*s<u ∧ 0<N ∧ N≤2^B := by
  have dist : u=elmDistance e (2*bayWidth d) := by
    have := R.sweet.lower.split
    unfold elmDistance
    omega
  have gap : g=e+4-4*bayHeight d := by have := R.sweet.grade;omega
  have top := (hb_data R.bad dist gap).2.1
  have ge : 524288≤e := by
    obtain ⟨n,S,HH,free,rfl,fail⟩ := R.bad
    exact cassia_failure HH free fail
  have sp : 19≤s := by rw [log];exact Nat.le_log_of_pow_le (by decide) ge
  have pow : 2^s≤e := by rw [log];exact Nat.pow_log_le_self _ (by omega)
  have gp := R.sweet.gap
  have lg := R.large
  have slim := (dr_balance R rfl).2.2.1
  have low := R.term.lower
  have small := R.term.small
  have ng := (ce_many R.bad R.sweet R.term R.form R.wu).1
  have np : 0<N := by omega
  have bound : 3*e<2*u^2 := by
    have cmp : 3*(2*N+1)≤2*u := by omega
    nlinarith only [R.form,R.wu,Nat.mul_le_mul_right u cmp]
  have big : 45*s<u := by
    by_contra! no
    nlinarith only [bound,(tr_log s sp).2,pow,Nat.pow_le_pow_left no 2]
  have sq : 8*N^2<e := by
    nlinarith only [R.form,Nat.mul_lt_mul_of_pos_right (show 4*N<u by omega) np,
      show u<2*w by omega]
  have hl : 2^(s+1)≤4*(2^B)^2 := by
    rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  rw [←log] at le
  have ns : N^2≤(2^B)^2 := by omega
  exact ⟨sp,by omega,big,np,(Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp ns⟩

theorem hp_room (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u)
    (hv : v=u-2*m) (hd : D=min J (A+C-m)) (tv : t≤v) (cut : 4*v<u)
    (log : s=Nat.log 2 e) (hb : B=s/2) (hi : i=min m (2*v)) :
    2*A+5*D+2*(B+2)<2*i := by
  obtain ⟨sp,gs,big,_,_⟩ := hp_scale R hw log hb
  have side := (fr_right R hw).1
  have mid := (dr_center R rfl).2.1
  have prec := R.precision
  have half := R.term.half
  have sm := R.term.small
  have eu : v+2*m=u := by rw [hv,Nat.sub_add_cancel half]
  have dj : D≤J := by rw [hd];exact min_le_left _ _
  have dv : D+m≤A+C := by
    apply (Nat.add_le_add_right (show D≤A+C-m by rw [hd];exact min_le_right _ _) m).trans
    rw [Nat.sub_add_cancel sm.le]
  have first : 10*D+u≤7*v := by linarith only [eu,dj,dv,mid,prec,tv]
  have second : 12*A+4*D≤2*u+v+3*g := by linarith only [side,eu,dj,mid,prec,tv]
  have beta : 2*B≤s := by rw [hb];omega
  rw [hi]
  rcases le_total m (2*v) with lt|lt
  · rw [min_eq_left lt]
    linarith only [eu,first,second,beta,big,gs,sp,cut]
  rw [min_eq_right lt]
  linarith only [first,second,beta,big,gs,sp,cut,Nat.zero_le D]

theorem hp_size (xa : a<2^A) (small : z^(2*N)<2^D) (bound : N≤2^B)
    (room : 2*A+5*D+2*(B+2)<2*i) :
    (2*N+1)*z^(4*N)*(a*z^N-1)<2^i := by
  have lim : 2*N+1≤2^(B+2) := by
    have pos : 0<2^B := by positivity
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    omega
  have aux : ((2*N+1)*z^(4*N)*(a*z^N))^2 ≤ 2^(2*A+5*D+2*(B+2)) := by
    rw [show ((2*N+1)*z^(4*N)*(a*z^N))^2=a^2*(z^(2*N))^5*(2*N+1)^2 by
      rw [pow_mul z 4 N,pow_mul z 2 N];ring]
    rw [pow_add,pow_add 2 (2*A),mul_comm 2 A,pow_mul 2 A,mul_comm 5 D,pow_mul 2 D,
      mul_comm 2 (B+2),pow_mul 2 (B+2)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left xa.le 2)
      (Nat.pow_le_pow_left small.le 5)) (Nat.pow_le_pow_left lim 2)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul 2 i,mul_comm i 2]
  exact aux.trans_lt (Nat.pow_lt_pow_right (by decide) room)

theorem hp_impossible (R : DrBad e d u g k q N w r m A C a b T p t J h) (gt : 1<z) (cap : z≤2^p)
    (res : d ≡ z [MOD 2^t]) : False := by
  let v := u-2*m
  let D := min J (A+C-m)
  let s := Nat.log 2 e
  let B := s/2
  let i := min m (2*v)
  obtain ⟨hw,eq⟩ := ecm_integer R gt cap res
  obtain ⟨tv,dm,_⟩ := fr_value R hw (rfl : v=u-2*m) eq res
  obtain ⟨cut,low,md⟩ := gy_cut R gt cap hw rfl eq dm
  have hit := gy_identity R hw rfl eq (min_le_left m (2*v))
    (by unfold i;omega : i≤v+v) low md
  have small := gy_small R gt cap eq (rfl : D=min J (A+C-m))
  have lim := (hp_scale R hw (rfl : s=Nat.log 2 e) (rfl : B=s/2)).2.2.2.2
  have room := hp_room R hw rfl (rfl : D=min J (A+C-m)) tv cut rfl rfl (rfl : i=min m (2*v))
  have top := hp_size R.term.xa small lim room
  have dv := (Nat.modEq_iff_dvd' low.le).mp md.symm
  have bot := Nat.le_of_dvd (Nat.sub_pos_of_lt low) dv
  have more : N*2^v<(2*N+1)*z^(4*N)*(a*z^N-1) := by
    have pre := Nat.le_mul_of_pos_right (2*N+1) (by positivity : 0<z^(4*N))
    exact (Nat.mul_lt_mul_of_pos_right (show N<(2*N+1)*z^(4*N) by omega)
      (by positivity : 0<2^v)).trans_le (Nat.mul_le_mul_left _ bot)
  exact more.ne' (Nat.ModEq.eq_of_lt_of_lt hit top (more.trans top))

theorem hp_weighted {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (np : N=bayWidth d/u+1) (gt : 1<z) (cap : z≤2^p) (res : d ≡ z [MOD 2^t]) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  have pp : 0<p := by
    by_contra! no
    rw [show p=0 by omega,pow_zero] at cap
    omega
  by_contra! fail
  obtain ⟨w,m,A,C,a,b,T,h,R⟩ := dr_witness bad H large weight qp saving np rfl pp
    (fun term => bg_residue term (by decide : 0<1) gt cap (by simpa only [mul_one] using res)) fail
  exact hp_impossible R gt cap res

theorem hp_integer (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u)
    (gt : 1<z) (cap : z≤2^p) (res : d ≡ z [MOD 2^t]) :
    2*u^2+u*min (4*t) u<(3*e+u)*g+4*u*((2*(bayWidth d/u+1)+1)*p) := by
  obtain ⟨_,k,q,H,_⟩ := mu_data bad dist gap large
  have out := hp_weighted (P:=1) (Q:=1) (r:=0) bad H large
    (.inl (by simpa using H.upper.le)) (by decide) (by simp) rfl gt cap res
  simpa using out

#print axioms hp_scale
#print axioms hp_room
#print axioms hp_size
#print axioms hp_impossible
#print axioms hp_weighted
#print axioms hp_integer

end FiveSeedForest
