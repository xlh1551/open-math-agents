import AgeratumPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A C K L Y x n d : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem agr_below {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gap : ∀i∈Icc 1 Y, ¬(A+i).Prime)
    (right : padicValNat 2 n≤4*(A+Y)) : bayHeight d≤A := by
  have top := fern_candidate D free
  by_contra bad
  have mem : bayHeight d-A∈Icc 1 Y := mem_Icc.mpr ⟨by omega,by omega⟩
  apply gap _ mem
  rw [Nat.add_sub_of_le (by omega : A≤bayHeight d)]
  exact (camellia_leaf D free).2.1

theorem agr_interval {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gap : ∀i∈Icc 1 (C*x), ¬(A+i).Prime)
    (left : 4*(A+C*x)≤padicValNat 2 n+L)
    (right : padicValNat 2 n≤4*(A+C*x))
    (size : 4*(A+C*x)<2^(7*x+1)) (budget : L+7*K*x≤4*C*x) :
    4*bayHeight d+K*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n := by
  have bound := agr_below D free gap right
  have log : Nat.log 2 (padicValNat 2 n)≤7*x := by
    by_cases z : padicValNat 2 n=0
    · simp [z]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow z (right.trans_lt size))
  have saving := Nat.mul_le_mul_left K log
  rw [show K*(7*x)=7*K*x by ring] at saving
  rw [mul_assoc 4 C x] at budget
  omega

#print axioms agr_below
#print axioms agr_interval

end FiveSeedForest
