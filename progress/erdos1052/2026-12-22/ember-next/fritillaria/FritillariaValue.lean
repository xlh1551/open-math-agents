import EchiumNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem fr_fraction {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (np : N=bayWidth d/u+1) (bp : 0<B) (gt : B<z) (cap : z≤2^p)
    (res : d*B ≡ z [MOD 2^t]) (frac : ¬ B∣z) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  have pp : 0<p := by
    by_contra! no
    rw [show p=0 by omega,pow_zero] at cap
    omega
  by_contra! fail
  obtain ⟨w,m,A,C,a,b,T,h,R⟩ := dr_witness bad H large weight qp saving np rfl pp
    (fun term => bg_residue term bp gt cap res) fail
  have eq := (ecm_collapse R bp gt cap res).2
  apply frac
  apply (Nat.pow_dvd_pow_iff (by omega : 2*N+1≠0)).mp
  rw [←eq]
  exact dvd_mul_left _ _

theorem fr_power (od : Odd d) (oz : Odd z)
    (hit : d^(2*N+1) ≡ z^(2*N+1) [MOD 2^v]) : d ≡ z [MOD 2^v] := by
  induction v with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ v ih =>
    have md := ih (hit.of_dvd (pow_dvd_pow 2 (Nat.le_succ v)))
    have sq : d^2 ≡ z^2 [MOD 2^(v+1)] := by
      have dv : 2∣d+z := by have hd := Nat.odd_iff.mp od;have hz := Nat.odd_iff.mp oz;omega
      have eq := (md.mul_right' (d+z)).of_dvd (Nat.mul_dvd_mul (dvd_refl _) dv)
      rw [mul_add,mul_add,mul_comm z d,add_comm (d*z) (z*z)] at eq
      rw [pow_succ,pow_two,pow_two]
      exact Nat.ModEq.add_right_cancel' _ eq
    rw [pow_succ d (2*N),pow_succ z (2*N),pow_mul d 2 N,pow_mul z 2 N] at hit
    exact Nat.ModEq.cancel_left_of_coprime
      (((Nat.coprime_two_left.mpr oz).pow_left (v+1)).pow_right 2 |>.pow_right N)
      (((sq.pow N).symm.mul_right d).trans hit)

theorem fr_right (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u) :
    4*A+u=2*m+2*(A+C)+g ∧ 2^w∣b+d^N := by
  rcases R.term.side with ⟨he,_⟩|⟨_,rest⟩
  · have := Nat.odd_iff.mp R.sweet.odd
    omega
  exact rest

theorem fr_norm (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u) (hv : v=u-2*m)
    (iw : i≤w) : T ≡ 2^v*(d*a^2)+d^(2*N+1) [MOD 2^i] := by
  have pre := ((iris_inverse R.sweet.lower).of_dvd
    (pow_dvd_pow 2 (by omega : i≤u))).mul_right T
  rw [one_mul,mul_comm q,mul_assoc,R.term.raw.norm,←hv,mul_add,mul_left_comm d] at pre
  have sq := (ecm_square (fr_right R hw).2).of_dvd (pow_dvd_pow 2 iw)
  refine pre.symm.trans ?_
  rw [pow_succ' d (2*N),mul_comm 2 N,pow_mul d N 2]
  exact (sq.mul_left d).add_left _

theorem fr_value (R : DrBad e d u g k q N w r m A C a b T p t J h) (hw : w+m=u) (hv : v=u-2*m)
    (eq : T=z^(2*N+1)) (res : d ≡ z [MOD 2^t]) :
    t≤v ∧ d ≡ z [MOD 2^v] ∧ ¬ d ≡ z [MOD 2^(v+1)] := by
  have half := R.term.half
  have lo := R.low
  have prec := R.precision
  have tm := (dr_balance R rfl).2.2.2
  have od : Odd d := Nat.odd_iff.mpr (by have := R.sweet.eight;omega)
  have dm : d ≡ 1 [MOD 2] := Nat.odd_iff.mp od
  have oz := Nat.odd_iff.mpr (show z%2=1 from
    (res.symm.of_dvd (dvd_pow_self 2 (by omega : t≠0))).trans dm)
  have link := R.term.raw.link
  rw [mul_comm a b] at link
  have aa := ecm_product (fr_right R hw).2 link (by omega : 1≤w) (by omega)
  rw [pow_one] at aa
  have am : a ≡ 1 [MOD 2] := by
    simpa only [one_pow,mul_one] using ((dm.pow N).symm.mul_left a).trans aa
  have coeff := dm.mul (am.pow 2)
  rw [one_pow,mul_one] at coeff
  have top := fr_norm R hw hv (by omega : v+1≤w)
  rw [eq,pow_succ 2 v] at top
  have shift := top.trans ((coeff.mul_left' (2^v)).add_right (d^(2*N+1)))
  rw [mul_one,←pow_succ] at shift
  have no : ¬ d ≡ z [MOD 2^(v+1)] := by
    intro hdz
    have dv := Nat.add_modEq_right_iff.mp (shift.symm.trans (hdz.pow (2*N+1)).symm)
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self v)).not_ge
      (Nat.le_of_dvd (by positivity) dv)
  refine ⟨?_,fr_power (N:=N) od oz ?_,no⟩
  · by_contra! lt
    exact no (res.of_dvd (pow_dvd_pow 2 lt))
  have md := shift.of_dvd (pow_dvd_pow 2 (Nat.le_succ v))
  exact (md.trans (Nat.add_modEq_right_iff.mpr (dvd_refl _))).symm

#print axioms fr_fraction
#print axioms fr_power
#print axioms fr_right
#print axioms fr_norm
#print axioms fr_value

end FiveSeedForest
