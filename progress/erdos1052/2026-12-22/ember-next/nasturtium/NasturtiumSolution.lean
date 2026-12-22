import NasturtiumOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_solution (H : Sweetpea e d j h u g m q)
    (eq : A*q+1=a*2^n) (early : 2*n+t=u) :
    (2^n)^5∣d-1+1+A*nastSeries a (2^t*A^2) (2^n) := by
  have wide := H.room
  have base : 2^u*d^2+1 ≡ d*q [MOD (2^n)^5] := by
    rw [←pow_mul]
    exact H.lower.main.of_dvd (pow_dvd_pow _ (by omega))
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 H.odd.pos.ne') ((2^j-d)^2)
  have oq : Odd q := (Nat.odd_mul.mp (Nat.odd_iff.mpr
    (show d*q%2=1 by have := H.lower.first;omega))).2
  have sc : 2^u*A^2=2^t*A^2*(2^n)^2 := by
    rw [←pow_mul,mul_comm n 2,←early,pow_add]
    ring
  have div : (2^n)^2∣2^u := by
    rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)
  rw [Nat.sub_add_cancel (by have := H.lower.big;omega : 1≤d)]
  exact nast_lift (nast_root eq sc) base (((Nat.coprime_two_left.mpr oq).pow_left n).pow_left 5) div

#print axioms nast_solution

end FiveSeedForest
