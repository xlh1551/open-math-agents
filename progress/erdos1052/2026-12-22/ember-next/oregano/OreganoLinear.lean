import OreganoRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_linear {σ : ℤ} (sgn : σ.natAbs=1)
    (np : 2≤N) (bm : B≤W^2) (qm : q≤W) (sq : R^2=B*T)
    (box : OreganoBox (T+1) R N k W α h) :
    OreganoBox (T+1) R N k W ((2*σ*R-q)*α) (5*W*h) ∧
    OreganoBox (T+1) R N k W ((q+2*σ*R)*α) (5*W*h) := by
  have rad := oregano_scale (2*σ) (oregano_radius box np bm sq)
  have reg := oregano_scale (q:ℤ) box
  rw [Int.natAbs_mul,sgn,mul_one,show (2:ℤ).natAbs=2 by decide,←mul_assoc (2*σ)] at rad
  rw [Int.natAbs_natCast] at reg
  have cost : 2*(2*W*h)+q*h≤5*W*h := by
    rw [←mul_assoc,←add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sub_mul,add_mul]
  exact ⟨oregano_mono (oregano_sub rad reg) cost,
    oregano_mono (oregano_add reg rad) ((add_comm _ _).trans_le cost)⟩

theorem oregano_quadratic_cost (bm : B≤W^2) (qm : q≤W) :
    q^2+4*B+4*q*(2*W*2)≤21*W^2 := by
  have l := Nat.pow_le_pow_left qm 2
  have r : q*W≤W^2 := by rw [pow_two];exact Nat.mul_le_mul_right W qm
  rw [show 4*q*(2*W*2)=16*(q*W) by ring]
  omega

theorem oregano_constant (bm : B≤W^2) (qm : q≤W) : q^2+4*B≤5*W^2 := by
  have := Nat.pow_le_pow_left qm 2
  omega

#print axioms oregano_linear
#print axioms oregano_quadratic_cost
#print axioms oregano_constant

end FiveSeedForest
