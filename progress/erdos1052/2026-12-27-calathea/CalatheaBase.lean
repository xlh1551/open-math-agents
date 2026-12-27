import BouvardiaComplete
import Mathlib.Data.Nat.Find

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




def cltB (d : ℕ) := 11*79^d

def cltCut (d : ℕ) := 8*d+7

theorem clt_big {a d : ℕ} (hi : cltCut d≤a) : cltB d≤2^a := by
  unfold cltB
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) hi)
  unfold cltCut
  rw [pow_add,pow_mul,mul_comm _ ((2:ℕ)^7)]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

theorem clt_round {A B P Y k j : ℕ} (hi : B≤A) (lo : 1<P) (small : P≤B)
    (odd : Odd P) (step : (A+1)*Y=A*2^k+1) (ceil : Y≤2^j*P) :
    B*Y+2^j*P≤B*(2^j*P) := by
  have pos : 0<(2:ℕ)^k := by positivity
  have y : Y≤2^k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A)
    rw [step,Nat.succ_mul]
    omega
  have gap : 2^k+2^j≤2^j*P := by
    by_cases low : k≤j
    · have pp := Nat.pow_le_pow_right (by decide : 0<2) low
      have bound := Nat.mul_le_mul_left (2^j) (show 2≤P by omega)
      omega
    let u := 2^(k-j)
    have eq : 2^k=(2:ℕ)^j*u := by
      unfold u
      rw [←pow_add,Nat.add_sub_of_le (by omega : j≤k)]
    have even : 2∣u := dvd_pow_self 2 (by omega : k-j≠0)
    have lt : u<P := by
      by_contra! bad
      have above : P+1≤u := by have := Nat.odd_iff.mp odd;omega
      have large := Nat.mul_le_mul_left A (Nat.mul_le_mul_left (2^j) above)
      rw [mul_add,mul_one,mul_add,←eq] at large
      have extra := Nat.mul_le_mul_right (2^j) (small.trans hi)
      rw [mul_comm P _] at extra
      have upper := Nat.mul_le_mul_left (A+1) ceil
      rw [step,add_mul,one_mul] at upper
      omega
    rw [eq,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  have lower := Nat.mul_le_mul_left B (show Y+2^j≤2^j*P by omega)
  rw [mul_add] at lower
  have extra := Nat.mul_le_mul_left (2^j) small
  rw [mul_comm _ B] at extra
  omega

#print axioms clt_big
#print axioms clt_round

end FiveSeedForest
