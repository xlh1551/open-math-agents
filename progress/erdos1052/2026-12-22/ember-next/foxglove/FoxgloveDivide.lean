import FoxgloveShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W Z : ℕ}

theorem fox_first (H : FoxShape u x y b S W B)
    (odd : Odd d) (eq : q=B+1+4*b*U)
    (hit : d^2+B ≡ d*q [MOD 4*b*B]) :
    d ≡ 1+4*b*U [MOD 4*b*B] := by
  obtain ⟨_,_,_,bd,_⟩ := fox_sizes H
  have cop : Nat.Coprime (4*b*B) d := by
    rw [H.base,H.value,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
    exact (Nat.coprime_two_right.mpr odd).symm.pow_left _
  have first : d ≡ 1 [MOD 4*b] := by
    apply Nat.ModEq.cancel_left_of_coprime (cop.of_dvd_left (dvd_mul_right _ _))
    rw [mul_one,←sq]
    have sm := hit.of_dvd (dvd_mul_right (4*b) B)
    have qm : q ≡ 1 [MOD 4*b] := by
      rw [eq]
      apply (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans
      exact Nat.add_modEq_right_iff.mpr bd
    exact (Nat.add_modEq_left_iff.mpr bd).symm.trans (sm.trans
      (by simpa only [mul_one] using qm.mul_left d))
  have side := first.mul_right' B
  rw [one_mul] at side
  apply Nat.ModEq.cancel_left_of_coprime cop
  rw [←sq]
  apply Nat.ModEq.add_right_cancel side.symm
  rw [eq,show d*(B+1+4*b*U)=d*(1+4*b*U)+d*B by ring] at hit
  exact hit

theorem fox_split (H : FoxShape u x y b S W B)
    (odd : Odd d) (eq : q=B+1+4*b*U) (le : q≤d)
    (hit : d^2+B ≡ d*q [MOD 4*b*B*(2*B)]) :
    ∃ Y Z, d=1+4*b*Y ∧ Y=U+B*Z ∧ Z*d ≡ Y [MOD 2*B] := by
  have first := fox_first H odd eq (hit.of_dvd (dvd_mul_right _ _))
  obtain ⟨Z,hz⟩ := (Nat.modEq_iff_dvd' (by omega : 1+4*b*U≤d)).mp first.symm
  let Y := U+B*Z
  have val : d=1+4*b*Y := by unfold Y;rw [mul_add,←mul_assoc];omega
  refine ⟨Y,Z,val,rfl,?_⟩
  have bp : 0<b := by rw [H.base];positivity
  have sp := (fox_sizes H).2.2.2.2
  apply Nat.ModEq.mul_left_cancel' (by positivity : 4*b*B≠0)
  apply Nat.ModEq.add_left_cancel' (d*(1+4*b*U)+B)
  have a : d*(1+4*b*U)+B+4*b*B*(Z*d)=d^2+B := by
    rw [val];unfold Y;ring
  have c : d*(1+4*b*U)+B+4*b*B*Y=d*q := by rw [eq,val];ring
  rw [a,c]
  exact hit

#print axioms fox_first
#print axioms fox_split

end FiveSeedForest
