import BartoniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem bto_grow {x k : ℕ} (xp : 2≤x) (kp : 1≤k) :
    (x*k+2)^6≤(x+1)^6*3^(2*k) := by
  by_cases one : k=1
  · subst k
    have step := Nat.pow_le_pow_left (show 3*(x+2)≤4*(x+1) by omega) 6
    rw [mul_pow,mul_pow,show (3:ℕ)^6=729 by decide,show (4:ℕ)^6=4096 by decide] at step
    rw [mul_one,show (3:ℕ)^(2*1)=9 by decide]
    omega
  have price : k^6≤3^(2*k) := by
    rw [show 6=3*2 by decide,pow_mul,Nat.mul_comm 2 k,pow_mul]
    exact Nat.pow_le_pow_left (bap_cubic k) 2
  calc
    _ ≤ ((x+1)*k)^6 := Nat.pow_le_pow_left (by rw [add_mul,one_mul];omega) _
    _ = (x+1)^6*k^6 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ price

theorem bto_outer (k : ℕ) : k^6≤65*3^k := by
  by_cases lo : 6≤k
  · induction k,lo using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have step := Nat.pow_le_pow_left (show 6*(k+1)≤7*k by omega) 6
      rw [mul_pow,mul_pow,show (6:ℕ)^6=46656 by decide,show (7:ℕ)^6=117649 by decide] at step
      rw [pow_succ 3 k]
      omega
  have : k≤5 := by omega
  interval_cases k <;> decide

#print axioms bto_grow
#print axioms bto_outer

end FiveSeedForest
