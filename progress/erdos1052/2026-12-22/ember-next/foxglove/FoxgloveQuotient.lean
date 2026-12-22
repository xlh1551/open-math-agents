import FoxgloveCuts

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W P : ℕ}

theorem fox_reduce (H : FoxShape u x y b S W B)
    (small : A<3*B) (hit : F+B*(1+3*W^2) ≡ A+B*S [MOD 2*B*S]) :
    ∃ V, F=A+4*B*V ∧ 4*V+(1+3*W^2) ≡ S [MOD 2*S] := by
  have sd := (fox_sizes H).2.2.1
  have bp := (fox_sizes H).2.2.2.2
  have div : 4∣1+3*W^2 := by have := nerine_eight H.ow;omega
  have cmp : F ≡ A [MOD B*4] := by
    have dv : B*4∣2*B*S := by rw [mul_assoc 2];exact (Nat.mul_dvd_mul_left B sd).trans (dvd_mul_left _ _)
    have left : F+B*(1+3*W^2) ≡ F [MOD B*4] := Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left B div)
    have right : A+B*S ≡ A [MOD B*4] := Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left B sd)
    exact left.symm.trans ((hit.of_dvd dv).trans right)
  have le := cmp.symm.le_of_lt_add (by omega)
  obtain ⟨V,hv⟩ := (Nat.modEq_iff_dvd' le).mp cmp.symm
  rw [mul_comm B 4] at hv
  have val : F=A+4*B*V := by omega
  refine ⟨V,val,?_⟩
  apply Nat.ModEq.mul_left_cancel' bp.ne'
  apply Nat.ModEq.add_left_cancel' A
  rw [val,show A+4*B*V+B*(1+3*W^2)=A+B*(4*V+(1+3*W^2)) by ring,
    show 2*B*S=B*(2*S) by ring] at hit
  exact hit

theorem fox_three (H : FoxShape u x y b S W B) (adj : P+W=b ∨ b+W=P)
    (pd : 15∣P) (a1 : A+1=W^2+S*P) : 3∣A := by
  have pw : W^2 ≡ b^2 [MOD 3] := by
    rcases adj with minus|plus
    · have h : b ≡ W [MOD 3] := by unfold Nat.ModEq;omega
      exact (h.symm.pow 2)
    · exact (fox_directions (P:=b) (W:=W) (b:=P) (Or.inl plus) 3 (by omega)).symm
  have b3 : b^2%3=1 := by rw [H.base,←pow_mul];exact bell_even (by omega)
  have dv : 3∣S*P := dvd_mul_of_dvd_right (show 3∣P by omega) _
  unfold Nat.ModEq at pw
  omega

#print axioms fox_reduce
#print axioms fox_three

end FiveSeedForest
