import OreganoLinear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_quadratic (np : 2≤N) (len : 2*n≤N)
    (bm : B≤W^2) (qm : q≤W) (sq : R^2=B*T)
    (box : OreganoBox (T+1) R N k W α h) :
    OreganoBox (T+1) R N k W (((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n)*α) (21*W^2*h) := by
  have first := oregano_scale ((q:ℤ)^2) box
  have second := oregano_scale (4*(B:ℤ)) box
  have third := oregano_scale (4*(q:ℤ))
    (oregano_radius (oregano_power box (by omega) len) np bm sq)
  have combined := oregano_add (oregano_sub first second) third
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    show (4:ℤ).natAbs=4 by decide] at combined
  rw [add_mul,sub_mul,mul_assoc (4*(q:ℤ)),mul_assoc (4*(q:ℤ)),mul_assoc (R:ℤ)]
  apply oregano_mono combined
  rw [←mul_assoc (2*W),←mul_assoc (4*q),←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (oregano_quadratic_cost bm qm)

theorem oregano_cost {σ : ℤ} (sgn : σ.natAbs=1) (np : 2≤N) (len : 2*n≤N)
    (bm : B≤W^2) (qm : q≤W) (sq : R^2=B*T)
    (c : γ=((q^2+4*B:ℕ):ℤ))
    (form : β^2=(2*σ*R-q)^2*((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n))
    (box : OreganoBox (T+1) R N k W α h) :
    OreganoBox (T+1) R N k W ((β^2-γ^2)*α) (550*W^4*h) := by
  have quad := oregano_quadratic np len bm qm sq box
  have once := (oregano_linear sgn np bm qm sq quad).1
  have twice := (oregano_linear sgn np bm qm sq once).1
  have reg := oregano_scale (γ^2) box
  rw [sub_mul,form,mul_assoc ((2*σ*R-q)^2),pow_two (2*σ*R-q),mul_assoc (2*σ*R-q)]
  apply oregano_mono (oregano_sub twice reg)
  rw [Int.natAbs_pow,c,Int.natAbs_natCast]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right h
    (Nat.pow_le_pow_left (oregano_constant bm qm) 2)) _).trans
  exact le_of_eq (by ring)

#print axioms oregano_quadratic
#print axioms oregano_cost

end FiveSeedForest
