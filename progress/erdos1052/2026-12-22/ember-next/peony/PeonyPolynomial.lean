import PeonyLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_budget (H : PeonyLower e d a h u q) (cost : s+2*h≤a) :
    2^u*2^s≤q := by
  have step : 2^u*(2^(a-h))^2≤2^a*q :=
    (Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left H.low 2)).trans
      ((Nat.le_add_right _ 1).trans (H.first.le.trans (Nat.mul_le_mul_right q H.below.le)))
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^a by positivity)
  rw [←pow_mul,←pow_add] at step
  rw [←pow_add,←pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : a+(u+s)≤u+(a-h)*2)) step

theorem peony_exclude {Z : ℤ} (bp : 0<B) (large : 4*B≤q)
    (eq : (B:ℤ)*Z^2+1=Z*q) : False := by
  have prod : 0<Z*(q:ℤ) := by
    rw [←eq]
    positivity
  have pos : 0<Z := pos_of_mul_pos_left prod (Int.natCast_nonneg _)
  have fac : (1:ℤ)=Z*((q:ℤ)-B*Z) := by linarith only [eq]
  have le : Z≤1 := Int.le_of_dvd (by decide : (0:ℤ)<1) ⟨_,fac⟩
  rw [show Z=1 by omega,one_pow,mul_one,one_mul] at eq
  omega

theorem peony_abs {Z : ℤ} (bp : 0<B) (large : 4*B≤q) (bd : B*X≤q)
    (sz : Z.natAbs<X) : ((B:ℤ)*Z^2+1-Z*q).natAbs<2*q*X := by
  apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
  apply lt_of_le_of_lt (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_one,Int.natAbs_natCast,
    Int.natAbs_natCast,Int.natAbs_pow]
  have l : B*Z.natAbs^2<q*X := by
    apply (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left sz (by decide : (2:ℕ)≠0)) bp).trans_le
    rw [sq,←mul_assoc]
    exact Nat.mul_le_mul_right _ bd
  have r := Nat.mul_lt_mul_of_pos_right sz (show 0<q by omega)
  rw [mul_comm X q] at r
  rw [mul_assoc]
  omega

theorem peony_lift {Z : ℤ} (H : PeonyLower e d a h u q)
    (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z)
    (size : Z.natAbs<2^s) (cost : s+2*h≤a) (two : 2≤s) :
    2^h<2*q*2^s := by
  let B := (2:ℕ)^u
  have bp : 0<B := by unfold B;positivity
  have bd : B*2^s≤q := peony_budget H cost
  have large : 4*B≤q := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0<2) two)).trans bd
  have quad : B*d^2+1 ≡ d*q [MOD 2^h] := H.main.of_dvd (pow_dvd_pow _ H.ha)
  have m := Int.natCast_modEq_iff.mpr quad
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_mul] at m
  have eq : Int.ModEq ((2^h:ℕ):ℤ) ((B:ℤ)*Z^2+1) (Z*q) :=
    (((hit.pow 2).mul_left (B:ℤ)).add_right 1).symm.trans (m.trans (hit.mul_right _))
  by_contra! le
  have small := (peony_abs bp large bd size).trans_le le
  exact peony_exclude bp large (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp eq.symm) (by rw [Int.natAbs_natCast];exact small)))

#print axioms peony_budget
#print axioms peony_exclude
#print axioms peony_abs
#print axioms peony_lift

end FiveSeedForest
