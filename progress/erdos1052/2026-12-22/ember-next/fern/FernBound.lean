import EdelData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_bound {U V P k : ℤ} (pk : 0≤k) (pp : 0≤P)
    (sat : (U+V-P)^2≤4*U*V) (le : V≤k^2*P) : U≤(k+1)^2*P := by
  have aux : (U-V-P)^2≤(2*k*P)^2 := by
    nlinarith only [sat,mul_le_mul_of_nonneg_right le pp]
  have small : U-V-P≤2*k*P := by
    by_contra! no
    have := mul_self_lt_mul_self (by positivity : 0≤2*k*P) no
    rw [sq,sq] at aux
    exact this.not_ge aux
  nlinarith only [le,small]

theorem fern_norm {A C x y P k : ℤ} (disc : (q:ℤ)^2≤4*A*C)
    (eq : A*x^2+C*y^2-P=q*x*y) (pp : 0≤P) (pk : 0≤k) (le : C*y^2≤k^2*P) :
    A*x^2≤(k+1)^2*P := by
  apply fern_bound pk pp _ le
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_right disc (sq_nonneg (x*y))]

theorem fern_state {x y k : ℤ} (H : RoseState u q r x y)
    (disc : (q:ℤ)^2≤4*2^u) (pk : 0≤k)
    (le : y^2≤k^2*((q:ℤ)*2^r)) :
    (2:ℤ)^u*x^2≤(k+1)^2*((q:ℤ)*2^r) := by
  apply fern_norm (C:=1) (y:=y) (q:=q) (by rw [mul_one];exact disc) _ (by positivity) pk
    (by rwa [one_mul])
  linear_combination H.norm

#print axioms fern_bound
#print axioms fern_norm
#print axioms fern_state

end FiveSeedForest
