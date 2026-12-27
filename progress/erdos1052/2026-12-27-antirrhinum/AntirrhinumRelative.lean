import AnthyllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem atr_relative {w H C k : ℕ} (big : 2≤H)
    (size : w^2*(Nat.log 2 H)^3≤C*H^2) (cut : 16*C*k^2≤Nat.log 2 H) :
    k*w≤agrPi H := by
  let L := Nat.log 2 H
  have lp : 0<L := Nat.log_pos Nat.one_lt_two big
  have pp : 0<agrPi H := agr_pi_pos big
  have hp : 0<H := by omega
  have prime_bound : H≤4*L*agrPi H := calc
    H ≤ (L+1)*(agrPi H+1) := agr_pi_raw hp (Nat.lt_pow_succ_log_self Nat.one_lt_two H)
    _ ≤ (2*L)*(2*agrPi H) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*L*agrPi H := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0<L^3 from pow_pos lp 3)
  calc
    (k*w)^2*L^3 = k^2*(w^2*L^3) := by ring
    _ ≤ k^2*(C*H^2) := Nat.mul_le_mul_left _ size
    _ = (C*k^2)*H^2 := by ring
    _ ≤ (C*k^2)*(4*L*agrPi H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prime_bound 2)
    _ = (16*C*k^2)*(L^2*(agrPi H)^2) := by ring
    _ ≤ L*(L^2*(agrPi H)^2) := Nat.mul_le_mul_right _ cut
    _ = (agrPi H)^2*L^3 := by ring

#print axioms atr_relative

end FiveSeedForest
