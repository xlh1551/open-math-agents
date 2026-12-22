import WoodruffTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_large (gp : 3≤G) (large : k*(3*k+1)*G≤e) :
    9*k^2≤e ∧ 3*k^2*G≤e := by
  have le : 3*k^2*G≤e :=
    (Nat.mul_le_mul_right G (show 3*k^2≤k*(3*k+1) by
      rw [show 3*k^2=k*(3*k) by ring]
      exact Nat.mul_le_mul_left _ (by omega))).trans large
  exact ⟨by rw [show 9*k^2=3*k^2*3 by ring];exact (Nat.mul_le_mul_left _ gp).trans le,le⟩

theorem woodruff_slack (big : 9*k^2≤e) (small : 16*l^2≤e)
    (cap : e≤k*(w+2*l)) : 5*e≤6*(k*w) := by
  have le : 12*(k*l)≤e := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [show (12*(k*l))^2=9*k^2*(16*l^2) by ring,pow_two e]
    exact Nat.mul_le_mul big small
  rw [mul_add,mul_left_comm k 2] at cap
  omega

#print axioms woodruff_large
#print axioms woodruff_slack

end FiveSeedForest
