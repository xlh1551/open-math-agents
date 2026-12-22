import SedgeQuadratic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_cost {σ : ℤ} (sgn : σ.natAbs=1) (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤M) (qm : q≤M) (sq : R^2=B*T)
    (c : γ=((q^2+4*B:ℕ):ℤ))
    (form : β^2=(2*σ*R-q)^2*((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n))
    (box : SedgeBox (T+1) R N k α h) :
    SedgeBox (T+1) R N k ((β^2-γ^2)*α) (550*M^4*h) := by
  have quad := sedge_quadratic np len bp bm qm sq box
  have once := (sedge_linear sgn np bp bm qm sq quad).1
  have twice := (sedge_linear sgn np bp bm qm sq once).1
  have reg := sedge_scale (γ^2) box
  rw [sub_mul,form,mul_assoc ((2*σ*R-q)^2),pow_two (2*σ*R-q),mul_assoc (2*σ*R-q)]
  apply sedge_mono (sedge_sub twice reg)
  rw [Int.natAbs_pow,c,Int.natAbs_natCast]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right h
    (Nat.pow_le_pow_left (sedge_constant bp bm qm) 2)) _).trans
  exact le_of_eq (by ring)

#print axioms sedge_cost

end FiveSeedForest
