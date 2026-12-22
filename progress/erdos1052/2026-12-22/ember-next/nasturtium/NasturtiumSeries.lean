import MimosaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def nastSeries (a c X : ℕ) :=
  1+X*(a+X*((a^2+c)+X*((a^3+3*a*c)+X*(a^4+6*a^2*c+2*c^2))))

theorem nast_square (a C T X : ℕ) :
    (1+X*(a+X*(C+X*T)))^2 = 1+2*X*a+X^2*(a^2+2*C) +
      X^3*(2*T+2*a*(C+X*T)+X*(C+X*T)^2) := by ring

theorem nast_poly (a c X : ℕ) :
    ∃ R, a*X*nastSeries a c X+1+c*X^2*(nastSeries a c X)^2 =
      nastSeries a c X+X^5*R := by
  let C := a^2+c
  let E := a^4+6*a^2*c+2*c^2
  let T := a^3+3*a*c+X*E
  refine ⟨a*E+c*(2*T+2*a*(C+X*T)+X*(C+X*T)^2),?_⟩
  unfold nastSeries
  rw [nast_square]
  unfold T E C
  ring

theorem nast_root (eq : A*q+1=a*X) (scale : B*A^2=c*X^2) :
    A*nastSeries a c X*q+1+B*(A*nastSeries a c X)^2 ≡ 0 [MOD X^5] := by
  obtain ⟨R,val⟩ := nast_poly a c X
  rw [←eq,←scale] at val
  have id : A*nastSeries a c X*q+1+B*(A*nastSeries a c X)^2=X^5*R := by
    nlinarith only [val]
  rw [id]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

#print axioms nast_square
#print axioms nast_poly
#print axioms nast_root

end FiveSeedForest
