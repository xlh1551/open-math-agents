import SedgeLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_four (bp : 0<B) (bm : B≤M)
    (sq : R^2=B*T) : T^2≤R^4 ∧ R^4≤M^2*T^2 := by
  rw [show R^4=(R^2)^2 by ring,sq,mul_pow]
  exact ⟨Nat.le_mul_of_pos_left _ (by positivity),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bm _)⟩

theorem sedge_root (bm : B≤M) (qp : 0<q) (qm : q≤M) (tp : 0<T) (room : 4*M≤R)
    (eq : X^2+4*B=4*q*R*T^n+q^2) :
    R*T^n≤X^2 ∧ X^2≤5*M*(R*T^n) := by
  have first := Nat.le_mul_of_pos_right R (show 0<T^n by positivity)
  have qh : q^2≤M*(R*T^n) := by rw [pow_two];exact Nat.mul_le_mul qm (by omega)
  have top := Nat.mul_le_mul_right (R*T^n) qm
  have low := Nat.le_mul_of_pos_left (R*T^n) qp
  rw [mul_assoc (4*q),mul_assoc 4] at eq
  rw [mul_assoc 5]
  omega

theorem sedge_root_four (bp : 0<B) (bm : B≤M) (qp : 0<q) (qm : q≤M) (tp : 0<T)
    (room : 4*M≤R) (sq : R^2=B*T) (eq : X^2+4*B=4*q*R*T^n+q^2) :
    T^(2*n+1)≤X^4 ∧ X^4≤25*M^3*T^(2*n+1) := by
  obtain ⟨l,r⟩ := sedge_root bm qp qm tp room eq
  have co : (R*T^n)^2=B*T^(2*n+1) := by rw [mul_pow,sq];ring
  have lo := Nat.pow_le_pow_left l 2
  have hi := Nat.pow_le_pow_left r 2
  rw [co,←pow_mul] at lo
  rw [mul_pow,co,←pow_mul] at hi
  refine ⟨(Nat.le_mul_of_pos_left _ bp).trans lo,hi.trans ?_⟩
  calc
    _ ≤ (5*M)^2*(M*T^(2*n+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bm)
    _ = _ := by ring

#print axioms sedge_four
#print axioms sedge_root
#print axioms sedge_root_four

end FiveSeedForest
