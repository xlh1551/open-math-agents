import IrisCap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z B Q : ℤ}

theorem iris_cone (bp : 0<B) (qp : 0<Q) (low : 9*B≤2*Q^2)
    (high : 4*Q^2≤25*B) (xp : 0<x) (yp : -1≤y)
    (cone : 2*Q*y≤3*B*x) : 3*y≤Q*x ∧ y^2≤B*x^2 := by
  have bound : 3*y≤Q*x := by
    apply le_of_mul_le_mul_left _ qp
    nlinarith only [cone,mul_le_mul_of_nonneg_right low xp.le]
  refine ⟨bound,?_⟩
  by_cases pos : 0≤y
  · nlinarith only [mul_self_le_mul_self (by omega : 0≤3*y) bound,
      mul_le_mul_of_nonneg_right high (sq_nonneg x),mul_nonneg bp.le (sq_nonneg x)]
  rw [show y= -1 by omega]
  have := mul_le_mul_of_nonneg_left (acacia_one xp.ne') bp.le
  nlinarith only [this,bp]

theorem iris_energy (bp : 0<B) (qp : 0<Q) (low : 9*B≤2*Q^2)
    (high : 4*Q^2≤25*B) (xp : 0<x) (yp : -1≤y)
    (cone : 2*Q*y≤3*B*x) (step : Q*x-y=B*z) :
    0<z ∧ 2*Q*x≤3*B*z ∧ B*(5*B*z-Q*x)^2≤4*(5*B*x-Q*y)^2 := by
  obtain ⟨bound,sq⟩ := iris_cone bp qp low high xp yp cone
  have qx : 0<Q*x := by positivity
  refine ⟨pos_of_mul_pos_right (by rw [←step];omega) bp.le,by linarith only [bound,step],?_⟩
  have next : 5*B*z-Q*x=4*Q*x-5*y := by linarith only [step]
  rw [next]
  have pos : 0≤4*B*x^2-y^2 := by nlinarith only [sq,sq_nonneg y]
  nlinarith only [mul_nonneg (sub_nonneg.mpr high) pos]

theorem iris_start (H : RoseState u q j x (-1)) (xp : 0<x)
    (high : 4*(q:ℤ)^2≤25*2^u) :
    (5*2^u*x-(q:ℤ)*(-1))^2≤25*2^u*q*2^j := by
  have norm := H.norm
  have pos : 0≤(2:ℤ)^u*q*x := by positivity
  nlinarith only [high,pos,congrArg (fun t : ℤ => (2:ℤ)^u*t) norm,
    show 0≤(2:ℤ)^u by positivity]

#print axioms iris_cone
#print axioms iris_energy
#print axioms iris_start

end FiveSeedForest
