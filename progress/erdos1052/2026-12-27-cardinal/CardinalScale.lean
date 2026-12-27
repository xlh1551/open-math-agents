import CardinalRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {K m P t : ℕ}

theorem crd_linear (floor : 3 ≤ K) : 14*K ≤ 2^(2*K) := by
  induction K, floor using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.mul_succ 2 k, pow_add]
    omega

theorem crd_scale (floor : 3 ≤ K) (mcap : m ≤ 7*K) (count : t ≤ m)
    (mp : 1 ≤ m) (bound : m*2^m*P ≤ (m*2^m)^(2^t)) :
    P ≤ 2^(2^(9*K)) := by
  have base : m*2^m ≤ 2^(14*K) := by
    calc
      _ ≤ 2^m*2^m := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
      _ = 2^(m+m) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have exponent : 14*K*2^t ≤ 2^(9*K) := by
    calc
      _ ≤ 2^(2*K)*2^t := Nat.mul_le_mul_right _ (crd_linear floor)
      _ = 2^(2*K+t) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < m := mp
  calc
    P ≤ m*2^m*P := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ (m*2^m)^(2^t) := bound
    _ ≤ (2^(14*K))^(2^t) := Nat.pow_le_pow_left base _
    _ = 2^(14*K*2^t) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exponent

#print axioms crd_linear
#print axioms crd_scale

end FiveSeedForest
