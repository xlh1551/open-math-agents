import PrimroseShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_residue (odd : Odd D) (gd : G∣D) (base : G∣2^l-1)
    (left : Primrose D d J ξ (a+l*i) x) (right : Primrose D d J ξ (a+l*j) y) :
    x ≡ y [MOD G] := by
  have one : 1 ≡ 2^l [MOD G] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow l 2 (by decide))).mpr base
  have aux := left.residue.trans right.residue.symm
  have rel : 2^(a+l*i)*x ≡ 2^(a+l*j)*y [MOD D] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact aux
  have eq := rel.of_dvd gd
  rw [pow_add,pow_add 2 a, mul_assoc, mul_assoc (2^a)] at eq
  have short := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr (odd.of_dvd_nat gd)).pow_right a) eq
  rw [pow_mul,pow_mul] at short
  have step := (((one.pow i).mul_right x).trans short).trans ((one.pow j).mul_right y).symm
  simpa only [one_pow,one_mul] using step

theorem primrose_repeat (odd : Odd D) (gd : G∣D) (base : G∣2^l-1) (bd : D≤G*2^m)
    (left : Primrose D d J ξ (a+l*i) x) (right : Primrose D d J ξ (a+l*j) y)
    (li : a+l*i+m≤J) (lj : a+l*j+m≤J)
    (same : (d-1)/2^(a+l*i)%2^m=(d-1)/2^(a+l*j)%2^m) : x=y := by
  have eq := primrose_residue odd gd base left right
  have bits := primrose_bits left right li lj same
  have cop := (Nat.coprime_two_right.mpr (odd.of_dvd_nat gd)).pow_right m
  exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨eq,bits⟩).eq_of_lt_of_lt
    (left.bound.trans_le bd) (right.bound.trans_le bd)

theorem primrose_separate (odd : Odd D)
    (order : ∀ h : ℕ, 0<h → h<T → ¬D∣2^(l*h)-1)
    (left : Primrose D d J ξ (a+l*i) z) (right : Primrose D d J ξ (a+l*j) z)
    (lt : i<j) (top : j<T) : False := by
  have eq : a+l*j=a+l*i+l*(j-i) := by rw [Nat.mul_sub];have := Nat.mul_le_mul_left l lt.le;omega
  rw [eq] at right
  exact order (j-i) (by omega) (by omega) (primrose_equal odd left right)

#print axioms primrose_residue
#print axioms primrose_repeat
#print axioms primrose_separate

end FiveSeedForest
