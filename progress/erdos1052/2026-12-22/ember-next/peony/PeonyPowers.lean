import PeonySingle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_divides (H : PeonyLower e d a h u q) (t1 : t≤e) (t2 : t≤k*a) :
    d∣2^(e-t)*(2^a-d)^k+2^(k*a-t) := by
  have odd : Odd d := by
    obtain ⟨f,df⟩ := H.dvd
    have dv := dvd_pow_self 2 (show e≠0 by have := H.split;have := H.ha;have := H.high;omega)
    have od : Odd (d*f) := Nat.odd_iff.mpr (by rw [←df];omega)
    exact (Nat.odd_mul.mp od).1
  have rel : 2^a-d ≡ 2^a [MOD d] := by
    have z : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [Nat.sub_add_cancel H.below.le,add_zero] using (z.add_left (2^a-d)).symm
  apply ((Nat.coprime_two_right.mpr odd).pow_right t).dvd_of_dvd_mul_left
  rw [mul_add,←mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le t1,Nat.add_sub_of_le t2]
  apply Nat.modEq_zero_iff_dvd.mp
  apply (((rel.pow k).mul_left (2^e)).add_right (2^(k*a))).trans
  rw [←pow_mul,mul_comm a k,←add_one_mul]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left H.dvd _)

theorem peony_four (H : PeonyLower e d a h u q) (high : 4≤h) : 3*2^a<4*d := by
  have bd := Nat.mul_lt_mul_of_pos_left H.cap (by decide : 0<4)
  have large : 4*2^(a-h+2)≤2^a := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := H.ha;omega)
  omega

theorem peony_scale (H : PeonyLower e d a h u q) (high : 4≤h)
    (rp : 0<R) (kp : 0<k) (small : k*a-t<a)
    (eq : 2^(e-t)*(2^a-d)^k+2^(k*a-t)=d*R) :
    R*2^a*2^(h*k)<2^(2+(e-t)+a*k+2*k) := by
  have half : 2*2^(k*a-t)≤2^a := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) small
  have bd : R*2^a<4*2^(e-t)*(2^a-d)^k := by
    have large := Nat.mul_lt_mul_of_pos_right (peony_four H high) rp
    have x := half.trans (Nat.le_mul_of_pos_right (2^a) rp)
    nlinarith only [large,x,eq]
  apply (Nat.mul_lt_mul_of_pos_right bd (show 0<2^(h*k) by positivity)).trans
  apply (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left H.cap kp.ne') (show 0<4*2^(e-t) by positivity))
    (show 0<2^(h*k) by positivity)).trans_eq
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1
  rw [add_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right k H.ha
  omega

theorem peony_exponents (H : PeonyLower e d a h u q) (high : 4≤h)
    (kp : 0<k) (fit : k*a<e+a) :
    a+h*k<2+(e-min e (k*a))+a*k+2*k := by
  let t := min e (k*a)
  have dv := peony_divides H (min_le_left e (k*a)) (min_le_right e (k*a))
  obtain ⟨R,eq⟩ := dv
  have rp : 0<R := by
    by_contra! no
    rw [show R=0 by omega,mul_zero] at eq
    have : 0<2^(k*a-min e (k*a)) := by positivity
    omega
  have sm : k*a-t<a := by unfold t;have := H.high;have := H.ha;omega
  have bd := peony_scale H high rp kp sm eq
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left (2^a) rp)).trans_lt bd

#print axioms peony_divides
#print axioms peony_four
#print axioms peony_scale
#print axioms peony_exponents

end FiveSeedForest
