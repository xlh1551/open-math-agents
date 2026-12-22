import OxalisWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oxal_plus {P Q Z W J : ℕ} (left : OxalNode G P Z) (right : OxalNode G Q W)
    (gp : 0<G) (cop : Nat.Coprime 15 G) (eq : Q=P+G*J) :
    W/G ≡ Z/G+15*J [MOD 240] := by
  have r := right.hit
  rw [eq,show W+(P+G*J)=W+G*J+P by ring] at r
  have diff := Nat.ModEq.add_right_cancel' P ((Nat.modEq_zero_iff_dvd.mpr r).trans
    (Nat.modEq_zero_iff_dvd.mpr left.hit).symm)
  have same : W%G=Z%G := by
    have low := diff.of_mul_right 16
    have md : W+G*J ≡ W [MOD G] := Nat.add_modEq_left_iff.mpr (dvd_mul_right G J)
    exact md.symm.trans low
  have mod16 : W/G+J ≡ Z/G [MOD 16] := by
    apply Nat.ModEq.mul_left_cancel' gp.ne'
    apply Nat.ModEq.add_left_cancel' (W%G)
    rw [mul_add,←add_assoc,Nat.mod_add_div,same,Nat.mod_add_div]
    exact diff
  have mod15 : W/G ≡ Z/G [MOD 15] := by
    apply Nat.ModEq.cancel_left_of_coprime cop
    apply Nat.ModEq.add_left_cancel' (W%G)
    rw [Nat.mod_add_div,same,Nat.mod_add_div]
    exact Eq.trans right.unit (Eq.symm left.unit)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 16)).mp
  refine ⟨mod15.trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm,?_⟩
  unfold Nat.ModEq at mod16 ⊢
  omega

theorem oxal_minus {P Q Z W J : ℕ} (left : OxalNode G P Z) (right : OxalNode G Q W)
    (gp : 0<G) (ev : 2∣G) (eq : P+Q=G*J) :
    G*(W/G+Z/G+1) ≡ 2 [MOD 15] ∧ W/G+Z/G+1+J ≡ 0 [MOD 16] := by
  have sum := Nat.dvd_add left.hit right.hit
  rw [show Z+P+(W+Q)=W+Z+(P+Q) by ring,eq] at sum
  have cut := (dvd_mul_right G 16).trans sum
  have small : G∣W+Z := (Nat.dvd_add_iff_left (dvd_mul_right G J)).mpr cut
  have split : W+Z=(W%G+Z%G)+G*(W/G+Z/G) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  have rem : W%G+Z%G=G := by
    rw [split] at small
    have low := (Nat.dvd_add_iff_left (dvd_mul_right G _)).mpr small
    have lt := Nat.mod_lt W gp
    have lt' := Nat.mod_lt Z gp
    have non : W%G≠0 := by
      intro h
      have := ev.trans (Nat.dvd_of_mod_eq_zero h)
      have := right.odd
      omega
    obtain ⟨k,hk⟩ := low
    rcases k with _|_|k
    · rw [mul_zero] at hk;omega
    · simpa using hk
    have := Nat.mul_le_mul_left G (show 2≤k+1+1 by omega)
    omega
  have id : W+Z=G*(W/G+Z/G+1) := by rw [split,rem,add_comm G,mul_add G _ 1,mul_one]
  constructor
  · rw [←id]
    exact (show W ≡ 1 [MOD 15] from right.unit).add (show Z ≡ 1 [MOD 15] from left.unit)
  rw [id,←mul_add] at sum
  exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left gp sum)

#print axioms oxal_plus
#print axioms oxal_minus

end FiveSeedForest
