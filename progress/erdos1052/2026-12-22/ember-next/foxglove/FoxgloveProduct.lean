import FoxgloveDivide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W P Z : ℕ}

theorem fox_directions (adj : P+W=b ∨ b+W=P) (n : ℕ) (nb : n∣b) :
    P^2 ≡ W^2 [MOD n] := by
  rcases adj with minus|plus
  · have eq : P^2+b*W=W^2+b*P := by rw [←minus];ring
    apply (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left nb W)).symm.trans
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left nb _)
  rw [←plus]
  exact (show b+W ≡ W [MOD n] from Nat.add_modEq_right_iff.mpr nb).pow 2

theorem fox_product (H : FoxShape u x y b S W B)
    (adj : P+W=b ∨ b+W=P) (defU : U+b=P+b*W^2)
    (val : d=1+4*b*Y) (line : Y=U+B*Z) (hit : Z*d ≡ Y [MOD 2*B]) :
    Z+b+3*b*W^2 ≡ P+B [MOD 2*B] := by
  obtain ⟨_,eb,_,_,_⟩ := fox_sizes H
  have bd : b∣B := by rw [H.full];exact dvd_mul_right _ _
  have ym : Y ≡ P [MOD b] := by
    apply (show Y ≡ U [MOD b] by
      rw [line];exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left bd _)).trans
    apply (Nat.add_modEq_left_iff.mpr (dvd_refl b)).symm.trans
    rw [defU]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have dm : d ≡ 1 [MOD b] := by
    rw [val]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have zm : Z ≡ P [MOD b] := by
    have h := (hit.of_dvd (bd.trans (dvd_mul_left _ _))).trans ym
    simpa only [mul_one] using ((dm.symm.mul_left Z).trans h)
  have op : P%2=1 := by have := Nat.odd_iff.mp H.ow;omega
  have oz : Z ≡ 1 [MOD 2] := (zm.of_dvd eb).trans (show P ≡ 1 [MOD 2] from op)
  have pw : Z*Y ≡ W^2 [MOD b] := by
    apply (zm.mul ym).trans
    rw [←sq]
    exact fox_directions adj b (dvd_refl _)
  have prod := pw.mul_left' (4*b)
  rw [show 4*b*b=4*b^2 by ring] at prod
  have red := prod.of_dvd H.div
  have yz : Y ≡ U+B [MOD 2*B] := by
    rw [line,mul_comm B,mul_comm 2 B]
    simpa only [one_mul,mul_comm B 2] using (oz.mul_right' B).add_left U
  have aux : Z+4*b*W^2 ≡ U+B [MOD 2*B] := (red.symm.add_left Z).trans (by
    rw [show Z+4*b*(Z*Y)=Z*d by rw [val];ring]
    exact hit.trans yz)
  have res := aux.add_right b
  rw [show U+B+b=P+b*W^2+B by omega] at res
  apply Nat.ModEq.add_right_cancel' (b*W^2)
  convert res using 1 <;> ring

#print axioms fox_directions
#print axioms fox_product

end FiveSeedForest
