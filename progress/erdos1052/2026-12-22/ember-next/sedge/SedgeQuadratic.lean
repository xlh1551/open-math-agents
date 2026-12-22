import SedgeLinear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_quadratic (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤M) (qm : q≤M) (sq : R^2=B*T)
    (box : SedgeBox (T+1) R N k α h) :
    SedgeBox (T+1) R N k (((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n)*α) (21*M^2*h) := by
  have first := sedge_scale ((q:ℤ)^2) box
  have second := sedge_scale (4*(B:ℤ)) box
  have third := sedge_scale (4*(q:ℤ))
    (sedge_radius (sedge_power box (by omega) len) np bp sq)
  have combined := sedge_add (sedge_sub first second) third
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    show (4:ℤ).natAbs=4 by decide] at combined
  rw [add_mul,sub_mul,mul_assoc (4*(q:ℤ)),mul_assoc (4*(q:ℤ)),mul_assoc (R:ℤ)]
  apply sedge_mono combined
  rw [←mul_assoc (2*B),←mul_assoc (4*q),←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (sedge_quadratic_cost bp bm qm)

theorem sedge_constant (bp : 0<B) (bm : B≤M) (qm : q≤M) :
    q^2+4*B≤5*M^2 := by
  have mp : 0<M := by omega
  have h : B≤M^2 := bm.trans (by rw [pow_two];exact Nat.le_mul_of_pos_right _ mp)
  have l := Nat.pow_le_pow_left qm 2
  omega

#print axioms sedge_quadratic
#print axioms sedge_constant

end FiveSeedForest
