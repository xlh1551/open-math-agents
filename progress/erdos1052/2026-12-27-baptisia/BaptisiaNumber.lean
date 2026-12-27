import AvenaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem bap_cubic (n : ℕ) : n^3≤3^n := by
  by_cases lo : 3≤n
  · induction n,lo using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have step := Nat.pow_le_pow_left (show 3*(n+1)≤4*n by omega) 3
      rw [mul_pow,mul_pow,show (3:ℕ)^3=27 by decide,show (4:ℕ)^3=64 by decide] at step
      rw [pow_succ 3 n]
      omega
  have : n≤2 := by omega
  interval_cases n <;> decide

theorem bap_fifth (n : ℕ) : n^5≤4^(n+1) := by
  by_cases lo : 4≤n
  · induction n,lo using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have step := Nat.pow_le_pow_left (show 4*(n+1)≤5*n by omega) 5
      rw [mul_pow,mul_pow,show (4:ℕ)^5=1024 by decide,show (5:ℕ)^5=3125 by decide] at step
      rw [pow_succ 4 (n+1)]
      omega
  have : n≤3 := by omega
  interval_cases n <;> decide

theorem bap_grow {x k : ℕ} (xp : 2≤x) (kp : 1≤k) :
    (x*k+2)^5≤(x+1)^5*4^(k+1) := by
  by_cases one : k=1
  · subst k
    have step := Nat.pow_le_pow_left (show 2*(x+2)≤3*(x+1) by omega) 5
    rw [mul_pow,mul_pow,show (2:ℕ)^5=32 by decide,show (3:ℕ)^5=243 by decide] at step
    rw [mul_one,show (4:ℕ)^(1+1)=16 by decide]
    omega
  calc
    _ ≤ ((x+1)*k)^5 := Nat.pow_le_pow_left (by rw [add_mul,one_mul];omega) _
    _ = (x+1)^5*k^5 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (bap_fifth _)

#print axioms bap_cubic
#print axioms bap_fifth
#print axioms bap_grow

end FiveSeedForest
