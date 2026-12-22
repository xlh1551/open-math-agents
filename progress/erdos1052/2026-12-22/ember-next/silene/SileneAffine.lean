import SennaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem silene_slope (sq : D∣L^2) (step : x ≡ (1+L)*y [MOD D]) :
    y+L*x ≡ x [MOD D] := by
  have up := step.mul_left L
  rw [show L*((1+L)*y)=L*y+L^2*y by ring] at up
  have zero : L*y+L^2*y ≡ L*y [MOD D] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left sq y)
  apply ((up.trans zero).add_left y).trans
  rw [show y+L*y=(1+L)*y by ring]
  exact step.symm

theorem silene_affine (sq : D∣L^2) (steps : ∀ i<224, f i ≡ (1+L)*f (i+1) [MOD D])
    (hi : i ≤224) : f i+i*(L*f 0) ≡ f 0 [MOD D] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have prev := ih (by omega)
    have val := prev.mul_left L
    rw [show L*(f i+i*(L*f 0))=L*f i+L^2*(i*f 0) by ring] at val
    have clear : L*f i+L^2*(i*f 0) ≡ L*f i [MOD D] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left sq _)
    have follow := (val.symm.trans clear).add_left (f (i+1))
    rw [Nat.succ_mul,add_comm (i*(L*f 0)),←add_assoc]
    exact ((follow.trans (silene_slope sq (steps i (by omega)))).add_right _).trans prev

#print axioms silene_slope
#print axioms silene_affine

end FiveSeedForest
