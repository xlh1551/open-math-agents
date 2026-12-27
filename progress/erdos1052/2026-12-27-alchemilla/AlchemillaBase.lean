import AjugaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {J P X Y p i j : ℕ}

def alcU (P X i : ℕ) : ℕ := 8*(X+P*i)
def alcV (P Y j : ℕ) : ℕ := 8*(Y+P*j)+1

def alcNorm (P X Y : ℕ) (z : ℕ×ℕ) : ℕ := agsNorm (X+P*z.1) (Y+P*z.2)

def alcPairs (P X Y J : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 J) ×ˢ (Icc 1 J)).filter fun z => Nat.Coprime (alcU P X z.1) (alcV P Y z.2)

def alcBad (P X Y J p : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 J) ×ˢ (Icc 1 J)).filter fun z => p∣alcU P X z.1 ∧ p∣alcV P Y z.2

noncomputable def alcBig (P X Y J : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 J) ×ˢ (Icc 1 J)).filter fun z =>
    ∃ p : ℕ, p.Prime ∧ J<p ∧ ¬p∣8*P ∧ p∣alcU P X z.1 ∧ p∣alcV P Y z.2

theorem alc_identity (P X Y : ℕ) (z : ℕ×ℕ) :
    alcNorm P X Y z=(alcU P X z.1)^2+alcU P X z.1*alcV P Y z.2+(alcV P Y z.2)^2 := rfl

theorem alc_u_eq (pp : p.Prime) (nd : ¬p∣8*P)
    (left : p∣alcU P X i) (right : p∣alcU P X j) : i ≡ j [MOD p] := by
  have md := (Nat.modEq_zero_iff_dvd.mpr left).trans (Nat.modEq_zero_iff_dvd.mpr right).symm
  unfold alcU at md
  rw [mul_add,mul_add 8 X (P*j),←mul_assoc 8 P i,←mul_assoc 8 P j] at md
  exact Nat.ModEq.cancel_left_of_coprime (pp.coprime_iff_not_dvd.mpr nd)
    (Nat.ModEq.add_left_cancel' _ md)

theorem alc_v_eq (pp : p.Prime) (nd : ¬p∣8*P)
    (left : p∣alcV P Y i) (right : p∣alcV P Y j) : i ≡ j [MOD p] := by
  have md := (Nat.modEq_zero_iff_dvd.mpr left).trans (Nat.modEq_zero_iff_dvd.mpr right).symm
  unfold alcV at md
  have same := Nat.ModEq.add_right_cancel' 1 md
  rw [mul_add,mul_add 8 Y (P*j),←mul_assoc 8 P i,←mul_assoc 8 P j] at same
  exact Nat.ModEq.cancel_left_of_coprime (pp.coprime_iff_not_dvd.mpr nd)
    (Nat.ModEq.add_left_cancel' _ same)

#print axioms alc_identity
#print axioms alc_u_eq
#print axioms alc_v_eq

end FiveSeedForest
