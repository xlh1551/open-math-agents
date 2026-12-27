import BartoniaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem bov_step (k : ℕ) (kp : 2≤k) : k^6≤2^(4*k-2) := by
  induction k,kp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step := Nat.pow_le_pow_left (show 2*(k+1)≤3*k by omega) 6
    rw [mul_pow,mul_pow,show (2:ℕ)^6=64 by decide,show (3:ℕ)^6=729 by decide] at step
    rw [show 4*(k+1)-2=(4*k-2)+4 by omega,pow_add,show (2:ℕ)^4=16 by decide]
    omega

theorem bov_grow {x k : ℕ} (xp : 2≤x) (kp : 1≤k) :
    (x*k+3)^6≤(x+2)^6*2^(4*k-2) := by
  by_cases one : k=1
  · subst k
    have step := Nat.pow_le_pow_left (show 4*(x+3)≤5*(x+2) by omega) 6
    rw [mul_pow,mul_pow,show (4:ℕ)^6=4096 by decide,show (5:ℕ)^6=15625 by decide] at step
    rw [mul_one,show (2:ℕ)^(4*1-2)=4 by decide]
    omega
  calc
    _ ≤ ((x+2)*k)^6 := Nat.pow_le_pow_left (by rw [add_mul];omega) _
    _ = (x+2)^6*k^6 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (bov_step k (by omega))

theorem bov_outer (k : ℕ) : k^6≤64*2^(2*(k-1)) := by
  by_cases lo : 4≤k
  · induction k,lo using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have step := Nat.pow_le_pow_left (show 4*(k+1)≤5*k by omega) 6
      rw [mul_pow,mul_pow,show (4:ℕ)^6=4096 by decide,show (5:ℕ)^6=15625 by decide] at step
      rw [show 2*(k+1-1)=2*(k-1)+2 by omega,pow_add,show (2:ℕ)^2=4 by decide]
      omega
  have : k≤3 := by omega
  interval_cases k <;> decide

#print axioms bov_step
#print axioms bov_grow
#print axioms bov_outer

end FiveSeedForest
