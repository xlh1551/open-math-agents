import WoodruffBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_log (low : 19≤s) : 16*(8*(s+1))^2≤2^s := by
  induction s,low using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step := Nat.pow_le_pow_left (show 4*(8*(n+1+1))≤5*(8*(n+1)) by omega) 2
    rw [mul_pow,mul_pow 5] at step
    rw [pow_succ 2]
    norm_num only [Nat.reducePow] at step
    omega

theorem woodruff_poly (low : 3≤p) (big : 9*(tansySlope p)^2≤e) (cap : M≤e^8) :
    ∃ l : ℕ, M≤2^l ∧ 16*l^2≤e := by
  have le : 423801≤e := by
    have large : 217≤tansySlope p := by
      have := (tansy_lift_low low).2
      unfold tansySlope
      omega
    exact (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left large 2)).trans big
  let s := Nat.log 2 e
  refine ⟨8*(s+1),?_,?_⟩
  · have top := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    apply cap.trans
    rw [mul_comm 8, pow_mul]
    exact Nat.pow_le_pow_left top.le 8
  by_cases hi : 19≤s
  · exact (woodruff_log hi).trans (Nat.pow_log_le_self 2 (by omega : e≠0))
  have cmp := Nat.pow_le_pow_left (show 8*(s+1)≤8*19 by omega) 2
  exact (Nat.mul_le_mul_left _ cmp).trans ((by decide : 16*(8*19)^2≤423801).trans le)

#print axioms woodruff_log
#print axioms woodruff_poly

end FiveSeedForest
