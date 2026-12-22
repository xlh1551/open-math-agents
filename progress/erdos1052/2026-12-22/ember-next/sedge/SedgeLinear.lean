import SedgeLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_linear {σ : ℤ} (sgn : σ.natAbs=1)
    (np : 2≤N) (bp : 0<B) (bm : B≤M) (qm : q≤M) (sq : R^2=B*T)
    (box : SedgeBox (T+1) R N k α h) :
    SedgeBox (T+1) R N k ((2*σ*R-q)*α) (5*M*h) ∧
    SedgeBox (T+1) R N k ((q+2*σ*R)*α) (5*M*h) := by
  have rad := sedge_scale (2*σ) (sedge_radius box np bp sq)
  have reg := sedge_scale (q:ℤ) box
  rw [Int.natAbs_mul,sgn,mul_one,show (2:ℤ).natAbs=2 by decide,←mul_assoc (2*σ)] at rad
  rw [Int.natAbs_natCast] at reg
  have cost : 2*(2*B*h)+q*h≤5*M*h := by
    rw [←mul_assoc,←add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sub_mul,add_mul]
  exact ⟨sedge_mono (sedge_sub rad reg) cost,
    sedge_mono (sedge_add reg rad) ((add_comm _ _).trans_le cost)⟩

theorem sedge_quadratic_cost (bp : 0<B) (bm : B≤M) (qm : q≤M) :
    q^2+4*B+4*q*(2*B*2)≤21*M^2 := by
  have mp : 0<M := by omega
  have h : B≤M^2 := bm.trans (by rw [pow_two];exact Nat.le_mul_of_pos_right _ mp)
  have l := Nat.pow_le_pow_left qm 2
  have r : q*B≤M^2 := by rw [pow_two];exact Nat.mul_le_mul qm bm
  rw [show 4*q*(2*B*2)=16*(q*B) by ring]
  omega

#print axioms sedge_linear
#print axioms sedge_quadratic_cost

end FiveSeedForest
