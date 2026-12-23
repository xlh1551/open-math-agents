import HebeLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ile_square (x : ℕ) : x*x ≡ 1 [MOD x+1] := by
  apply Nat.ModEq.add_right_cancel' x
  rw [show x*x+x=x*(x+1) by ring,add_comm 1 x]
  exact (dvd_mul_left (x+1) x).modEq_zero_nat.trans (dvd_refl (x+1)).zero_modEq_nat

theorem ile_parity (div : D∣z) :
    (2*D∣z ∧ 2^z ≡ 1 [MOD 2^D+1]) ∨ 2^z ≡ 2^D [MOD 2^D+1] := by
  have cyc : 2^(2*D) ≡ 1 [MOD 2^D+1] := by
    rw [two_mul,pow_add]
    exact ile_square _
  obtain ⟨k,eq⟩ := div
  have rem : z%(2*D)=D*(k%2) := by
    rw [eq,mul_comm 2,Nat.mul_mod_mul_left]
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · rw [h,mul_zero] at rem
    exact Or.inl ⟨Nat.dvd_of_mod_eq_zero rem,wei_reduce cyc rem.symm⟩
  rw [h,mul_one] at rem
  exact Or.inr (wei_reduce cyc rem.symm)

theorem ile_hit (H : DorRun e d u g m t f x q a) (deep : R<a)
    (ones : rdoU d a R=2^R-1) (ip : i≤R) (dp : 0<D) (le : D≤a)
    (ha : 2^a ≡ X [MOD 2^D+1]) (hh : 2^(bayHeight d-1) ≡ Y [MOD 2^D+1])
    (kill : (X+1)*2^i ≡ 2*X*Y*2^i+1 [MOD 2^D+1]) : False := by
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have eqs : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    have sc := H.main.scale
    have gr := H.main.grade
    have lt := H.main.main.lt
    have sp := H.main.main.split
    have ux := H.main.ux
    unfold elmDistance
    omega
  have hl := (waterlily_room H.bad eqs).2.1
  have pos : 0<(2:ℕ)^D := by positivity
  obtain ⟨z,pr,factor⟩ := Nat.exists_prime_and_dvd (by omega : 2^D+1≠1)
  have bd := Nat.le_of_dvd (by omega : 0<2^D+1) factor
  have even : 2∣(2:ℕ)^D := dvd_pow_self 2 dp.ne'
  have oddz : z≠2 := by intro he;subst z;omega
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : D+2≤bayHeight d)
  rw [pow_add] at big
  have small : z<2^bayHeight d-1 := by omega
  have top := (dor_rdo_top H (by omega : i<a)).1
  rw [dor_tri_ones H deep ones ip] at top
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=E at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  let P := (d-1)/2^(bayWidth d-bayHeight d-(a+i))+1
  have fl' : P+(2^a+1)*2^i=2*2^a*2^(bayHeight d-1)*2^i+1 := by
    rw [add_mul,one_mul,←pow_add,show 2*2^a*2^(bayHeight d-1)*2^i=2^(bayHeight d+(a+i)) by
      rw [pow_add,pow_add,show 2^bayHeight d=2*2^(bayHeight d-1) by
        rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤bayHeight d)]]
      ring]
    have : 0<(2:ℕ)^i := by positivity
    unfold P
    omega
  have mod := (((ha.add_right 1).mul_right (2^i)).trans kill).trans
    (((((ha.mul_left 2).mul hh).mul_right (2^i)).add_right 1).symm)
  rw [←fl'] at mod
  have div : 2^D+1∣P := Nat.add_modEq_right_iff.mp mod.symm
  exact saffron_avoid H.bad pr oddz small _ (factor.trans div)

theorem ile_zero (ab : 2*y*Y=x*x) :
    (x+1)*y ≡ 2*x*Y*y+1 [MOD x+1] := by
  have rw1 : 2*x*Y*y+1=x*(x*x)+1 := by rw [←ab];ring
  rw [rw1]
  exact (dvd_mul_right (x+1) y).modEq_zero_nat.trans
    ((((ile_square x).mul_left x).add_right 1).trans (by rw [mul_one];exact (dvd_refl (x+1)).modEq_zero_nat)).symm

theorem ile_one (ab : 4*y=x*x) :
    (1+1)*y ≡ 2*1*x*y+1 [MOD x+1] := by
  apply Nat.ModEq.add_right_cancel' (2*y)
  rw [show (1+1)*y+2*y=x*x by rw [←ab];ring,
    show 2*1*x*y+1+2*y=(x+1)*(2*y)+1 by ring]
  exact (ile_square x).trans
    (((dvd_mul_right (x+1) (2*y)).modEq_zero_nat.add_right 1).trans (by rw [zero_add])).symm

theorem ile_double (H : DorRun e d u g m t f x q a) (deep : R<a)
    (ones : rdoU d a R=2^R-1) (dp : 0<D) (le : 2*D≤R+1)
    (da : D∣a) (dh : D∣bayHeight d-1) : 2*D∣a ∧ 2*D∣bayHeight d-1 := by
  have hit := fun {i X Y : ℕ} (ip : i≤R) =>
    ile_hit (X:=X) (Y:=Y) H deep ones ip dp (by omega)
  rcases ile_parity da with ⟨ad,ha⟩|ha <;> rcases ile_parity dh with ⟨hd,hh⟩|hh
  · exact ⟨ad,hd⟩
  · exfalso
    refine hit (by omega : 2*D-2≤R) ha hh (ile_one ?_)
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,←pow_add,show 2+(2*D-2)=D+D by omega]
  · exfalso
    refine hit (by omega : 2*D-1≤R) ha hh (ile_zero ?_)
    rw [mul_one,←pow_succ',←pow_add,show 2*D-1+1=D+D by omega]
  exfalso
  refine hit (by omega : D-1≤R) ha hh (ile_zero ?_)
  rw [←pow_succ',Nat.sub_add_cancel dp]

theorem ile_power (H : DorRun e d u g m t f x q a) (deep : R<a)
    (ones : rdoU d a R=2^R-1) (fit : 2^k≤R+1) : 2^k∣a ∧ 2^k∣bayHeight d-1 := by
  induction k with
  | zero => rw [pow_zero];exact ⟨one_dvd _,one_dvd _⟩
  | succ k ih =>
    rw [pow_succ'] at fit ⊢
    obtain ⟨da,dh⟩ := ih (by omega)
    exact ile_double H deep ones (by positivity) fit da dh

theorem ile_short (H : DorRun e d u g m t f x q a) (deep : R<a)
    (ones : rdoU d a R=2^R-1) : 132910002225*(R+1)<2*a := by
  have ap := H.ap
  have ha := (heb_phase H).2.1
  have odd : 132910002225∣a := (by decide +kernel : 132910002225∣68049921139200).trans ha
  have pp := (ile_power H deep ones (Nat.pow_log_le_self 2 (by omega : R+1≠0))).1
  have cop := (show Nat.Coprime 132910002225 2 by decide +kernel).pow_right (Nat.log 2 (R+1))
  have bound := Nat.le_of_dvd (by omega : 0<a) (cop.mul_dvd_of_dvd_of_dvd odd pp)
  have ls := Nat.lt_pow_succ_log_self (by decide : 1<2) (R+1)
  rw [pow_succ] at ls
  omega

theorem ile_high (H : DorRun e d u g m t f x q a)
    (bp : 0<b) (deep : b<a) (full : rdoV q m a b+1=2^b) :
    rdoU d a (b-1)=2^(b-1)-1 := by
  have pair := (dor_rdo_pair H deep).2
  have top := (dor_rdo_top H deep).2
  have cut := (dor_ste_cut (Nat.sub_le b 1) deep H).1
  rw [show b-(b-1)=1 by omega,pow_one] at cut
  have rel : 2^b=2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel bp]
  omega

#print axioms ile_square
#print axioms ile_parity
#print axioms ile_hit
#print axioms ile_zero
#print axioms ile_one
#print axioms ile_double
#print axioms ile_power
#print axioms ile_short
#print axioms ile_high

end FiveSeedForest
