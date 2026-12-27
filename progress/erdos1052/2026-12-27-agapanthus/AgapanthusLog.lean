import AgapanthusHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {E H P e h i j : ℕ}

theorem agp_expand (H P j : ℕ) : agpCenter H P j=4*H+13+16*P*j := by
  unfold agpCenter
  ring

theorem agp_disjoint (spacing : 1024<16*P) (lt : i < j) :
    agpCenter H P i+1024<agpCenter H P j := by
  have step := Nat.mul_le_mul_left (16*P) (show i+1≤j by omega)
  rw [mul_add,mul_one] at step
  simp only [agp_expand]
  omega

theorem agp_center (base : 4*H+13<16*P) (size : 16*P<2^504) (idx : j<2^520) :
    agpCenter H P j<2^1024 := by
  calc
    _ = 4*H+13+16*P*j := agp_expand H P j
    _ < 16*P*(j+1) := by rw [mul_add,mul_one];omega
    _ ≤ 2^504*2^520 := Nat.mul_le_mul size.le (by omega)
    _ = 2^1024 := by rw [←pow_add]

theorem agp_seven (height : 4*h+8205≤E) (left : E≤e+1024) (right : e≤E)
    (size : E<2^1024) : 4*h+7181≤e ∧ 4*h+7*Nat.log 2 e+20≤e := by
  have upper := Nat.log_lt_of_lt_pow (show e≠0 by omega) (right.trans_lt size)
  omega

theorem agp_eight (height : 4*h+8205≤E) (left : E≤e+85) (right : e≤E)
    (size : E<2^1016) : 4*h+8*Nat.log 2 e≤e := by
  have upper := Nat.log_lt_of_lt_pow (show e≠0 by omega) (right.trans_lt size)
  omega

theorem agp_original (height : 4*h+8205≤E) (left : E≤e+1024)
    (cap : Nat.log 2 e≤7196) : 4*h+Nat.log 2 e≤e+15 := by
  omega

#print axioms agp_expand
#print axioms agp_disjoint
#print axioms agp_center
#print axioms agp_seven
#print axioms agp_eight
#print axioms agp_original

end FiveSeedForest
