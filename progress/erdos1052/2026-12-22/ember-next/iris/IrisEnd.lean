import IrisRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z Q T B : ℤ}

theorem iris_product (bp : 0<B) (high : 4*Q^2≤25*B)
    (xp : 0<x) (cone : 2*Q*y≤3*B*x) (step : Q*x-y=T*z) :
    49*(B*Q*T)*(x*z)≤19*(5*B*x-Q*y)^2 := by
  have pos : 0≤225*(B*x)-38*(Q*y) := by
    nlinarith only [cone,mul_pos bp xp]
  have p1 := mul_nonneg (sub_nonneg.mpr cone) pos
  have p2 := mul_nonneg (sub_nonneg.mpr high) (show 0≤B*x^2 by positivity)
  have e1 := congrArg (fun v : ℤ => B*Q*x*v) step
  nlinarith only [p1,p2,e1]

theorem iris_end (qp : 0<(q:ℤ)) (low : 9*(2:ℤ)^u≤2*(q:ℤ)^2)
    (high : 4*(q:ℤ)^2≤25*2^u)
    (xp : 0<x) (yp : -1≤y) (cone : 2*(q:ℤ)*y≤3*2^u*x)
    (step : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (le : (5*2^u*x-(q:ℤ)*y)^2≤4^n*(25*2^u*q*2^w))
    (np : 0<n) : 0<z ∧ 1+x*z≤10*(4:ℤ)^n := by
  have c := (iris_cone (by positivity) qp low high xp yp cone).1
  have qx : 0<(q:ℤ)*x := by positivity
  have zp : 0<z := pos_of_mul_pos_right (by rw [←step];omega) (by positivity : 0≤(2:ℤ)^w)
  have p := iris_product (by positivity) high xp cone step
  have fact : 49*(x*z)≤475*(4:ℤ)^n := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ)<2^u*q*2^w)
    nlinarith only [p,le]
  have : (4:ℤ)^1≤4^n := pow_le_pow_right₀ (by decide) np
  exact ⟨zp,by omega⟩

#print axioms iris_product
#print axioms iris_end

end FiveSeedForest
