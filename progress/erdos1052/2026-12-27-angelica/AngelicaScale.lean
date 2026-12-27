import AnemoneComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R H J r w : ℕ}

theorem agl_log (rp : 0<R) (size : 2^(64*r)≤J)
    (low : 3*(16*(2*R)*J)^2≤H) : r ≤ Nat.log 2 H := by
  have jp : 0<J := (by positivity : 0<(2:ℕ)^(64*r)).trans_le size
  have pos : 0<16*(2*R)*J := by positivity
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    _ ≤ 2^(64*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ J := size
    _ ≤ 16*(2*R)*J := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (16*(2*R)*J)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ pos
    _ ≤ H := by omega

theorem agl_scale (rp : 0<R) (step : 1000*R≤r) (size : 2^(64*r)≤J)
    (low : 3*(16*(2*R)*J)^2≤H) (top : H<(64*(2*R)*J)^2)
    (mass : J^2≤40*w*2^(3*Nat.log 2 r/4)) :
    H^4 ≤ (64*(2*R))^8*40^4*w^4*(Nat.log 2 H)^3 := by
  have lg := agl_log rp size low
  have base : 2^(Nat.log 2 r) ≤ Nat.log 2 H :=
    (Nat.pow_log_le_self 2 (by omega : r≠0)).trans lg
  have cap : (2^(3*Nat.log 2 r/4))^4 ≤ (Nat.log 2 H)^3 := calc
    _ = 2^((3*Nat.log 2 r/4)*4) := (pow_mul _ _ _).symm
    _ ≤ 2^(Nat.log 2 r*3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(Nat.log 2 r))^3 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left base _
  calc
    _ ≤ ((64*(2*R))^2*J^2)^4 := Nat.pow_le_pow_left (by rw [← mul_pow];exact top.le) _
    _ ≤ ((64*(2*R))^2*(40*w*2^(3*Nat.log 2 r/4)))^4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ mass) _
    _ = (64*(2*R))^8*40^4*w^4*(2^(3*Nat.log 2 r/4))^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cap

#print axioms agl_log
#print axioms agl_scale

end FiveSeedForest
