import VervainTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_width (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) :
    (elmDistance e (2*F.width))^2<2*e*(e+4-4*F.cost m) := by
  have h := hibiscus_all_forests F mm least odd dvd
  dsimp only at h
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.sub_le (2*e) (elmDistance e (2*F.width))))
  rw [Nat.mul_sub]
  omega

theorem vervain_square (kp : 0<k) (cap : e≤k*u) (sq : u^2<2*e*G) :
    e<k*(3*k+1)*G := by
  have h : e<2*k^2*G := by
    refine Nat.lt_of_mul_lt_mul_right (show e*e<2*k^2*G*e from ?_)
    rw [←pow_two]
    apply (Nat.pow_le_pow_left cap 2).trans_lt
    rw [mul_pow]
    exact (Nat.mul_lt_mul_of_pos_left sq (show 0<k^2 by positivity)).trans_eq (by ring)
  apply h.trans_le
  apply Nat.mul_le_mul_right
  rw [show 2*k^2=k*(2*k) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms vervain_width
#print axioms vervain_square

end FiveSeedForest
