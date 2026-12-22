import NasturtiumSeries

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_step (sol : F*q+1+B*F^2 ≡ 0 [MOD M])
    (base : B*d^2+1 ≡ d*q [MOD M]) (oq : Nat.Coprime M q)
    (scale : M∣B*X) (low : d+F ≡ 0 [MOD X]) : d+F ≡ 0 [MOD M] := by
  have sm := low.mul_right d
  have sn := low.mul_right F
  rw [add_mul,zero_mul,mul_comm F d] at sm
  rw [add_mul,zero_mul,add_comm] at sn
  have sq : d^2 ≡ F^2 [MOD X] := by
    rw [sq,sq]
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (sm.trans sn.symm)
  have close := ((sq.mul_left' B).of_dvd scale).add_right 1
  apply Nat.ModEq.cancel_right_of_coprime oq
  rw [zero_mul,add_mul,add_comm]
  apply ((base.symm.trans close).add_left (F*q)).trans
  rw [add_comm (B*F^2),←add_assoc]
  exact sol

theorem nast_lift (sol : F*q+1+B*F^2 ≡ 0 [MOD X^5])
    (base : B*d^2+1 ≡ d*q [MOD X^5]) (oq : Nat.Coprime (X^5) q)
    (scale : X^2∣B) : X^5∣d+F := by
  have go : ∀ i : ℕ, i≤5 → ∀ Y, X^i∣B*Y → d+F ≡ 0 [MOD Y] → d+F ≡ 0 [MOD X^i] := by
    intro i hi Y h
    have dv := pow_dvd_pow X hi
    exact nast_step (sol.of_dvd dv) (base.of_dvd dv) (oq.of_dvd_left dv) h
  have r := go 2 (by decide) 1 (by rwa [mul_one]) Nat.modEq_one
  have s := go 4 (by decide) (X^2) (by
    rw [show 4=2+2 by decide,pow_add]
    exact mul_dvd_mul_right scale _) r
  apply Nat.modEq_zero_iff_dvd.mp
  apply go 5 le_rfl (X^4) _ s
  rw [show 5=1+4 by decide,pow_add]
  exact mul_dvd_mul_right ((pow_dvd_pow _ (by decide : 1≤2)).trans scale) _

#print axioms nast_step
#print axioms nast_lift

end FiveSeedForest
