import PeonyLeaves

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure PeonyLower (e d a h u q : ℕ) : Prop where
  dvd : d∣2^e+1
  split : e=2*a+u
  big : 1<d
  high : 3≤h
  ha : h≤a
  low : 2^(a-h)≤2^a-d
  cap : 2^a-d<2^(a-h+2)
  near : 2^a<2*d
  below : d<2^a
  first : 2^u*(2^a-d)^2+1=d*q
  main : 2^u*d^2+1 ≡ d*q [MOD 2^a]
  limit : q*2^(2*h)<2^(a+u+6)

theorem peony_order (le : d≤2^a) (dvd : d∣2^e+1) (split : e=2*a+u) :
    ∃q, 2^u*(2^a-d)^2+1=d*q := by
  have rel : 2^a-d ≡ 2^a [MOD d] := by
    have z : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [Nat.sub_add_cancel le,add_zero] using (z.add_left (2^a-d)).symm
  apply Nat.modEq_zero_iff_dvd.mp
  apply (((rel.pow 2).mul_left (2^u)).add_right 1).trans
  rw [←pow_mul,←pow_add,show u+a*2=e by omega]
  exact Nat.modEq_zero_iff_dvd.mpr dvd

theorem peony_quadratic (le : d≤2^a) (eq : 2^u*(2^a-d)^2+1=d*q) :
    2^u*d^2+1 ≡ d*q [MOD 2^a] := by
  let D := 2^a-d
  have z : 2^a ≡ 0 [MOD 2^a] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have id : d^2+D*2^a=D^2+d*2^a := by
    have link : D+d=2^a := Nat.sub_add_cancel le
    rw [←link];ring
  have rel := (Nat.ModEq.refl (a:=d^2)).add (z.mul_left D)
  rw [id] at rel
  have same : d^2 ≡ D^2 [MOD 2^a] := by
    simpa using rel.symm.trans ((Nat.ModEq.refl (a:=D^2)).add (z.mul_left d))
  rw [←eq]
  exact (same.mul_left _).add_right _

theorem peony_limit (ha : h≤a) (cap : D<2^(a-h+2)) (near : 2^a<2*d)
    (pos : 0<D) (eq : 2^u*D^2+1=d*q) : q*2^(2*h)<2^(a+u+6) := by
  have bd : 2^a*q≤4*2^u*D^2 := by
    have pp : 0<2^u*D^2 := by positivity
    nlinarith only [eq,pp,Nat.mul_le_mul_right q near.le]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^a))
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ bd).trans_lt
  apply (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left cap (by decide : (2:ℕ)≠0))
      (show 0<4*2^u by positivity)) (show 0<2^(2*h) by positivity)).trans_eq
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
  congr 1
  omega

theorem peony_lower (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (dvd : F.value∣2^e+1) (split : e=2*F.width+u) :
    ∃q,PeonyLower e F.value F.width (F.cost m) u q := by
  obtain ⟨high,ha,low,cap,near⟩ := nettle_interval F mm least rfl rfl rfl
  have pos : 0<2^(F.width-F.cost m) := by positivity
  have below : F.value<2^F.width := by omega
  obtain ⟨q,eq⟩ := peony_order below.le dvd split
  exact ⟨q,dvd,split,nettle_value_large F mm least,high,ha,low,cap,near,below,eq,
    peony_quadratic below.le eq,peony_limit ha cap near (by omega) eq⟩

#print axioms peony_order
#print axioms peony_quadratic
#print axioms peony_limit
#print axioms peony_lower

end FiveSeedForest
