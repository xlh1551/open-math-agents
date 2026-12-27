import CanterburyScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {T d L A K : ℕ}

theorem ctb_rate (dp : 1 ≤ d) (lp : 1 ≤ L) (high : K < 4^7*d^7)
    (price : d^(L-1)*T^L ≤ 4^L*15*A*K^L) :
    T^(7*L) ≤ (4^(2*L-1)*15*A)^7*K^(6*L+1) := by
  have dpos : 0 < d := dp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (d^7)^(L-1) by positivity)
  calc
    _ = (d^(L-1)*T^L)^7 := by
      rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, Nat.mul_comm (L-1) 7, Nat.mul_comm L 7]
    _ ≤ (4^L*15*A*K^L)^7 := Nat.pow_le_pow_left price _
    _ = K^(L-1) * ((4^L*15*A)^7*K^(6*L+1)) := by
      rw [mul_pow, ←pow_mul, show L*7 = L-1+(6*L+1) by omega, pow_add]
      ring
    _ ≤ (4^7*d^7)^(L-1) * ((4^L*15*A)^7*K^(6*L+1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high.le _)
    _ = _ := by
      rw [mul_pow, show 2*L-1 = (L-1)+L by omega, pow_add,
        show ((4:ℕ)^7)^(L-1) = (4^(L-1))^7 by rw [←pow_mul, ←pow_mul, Nat.mul_comm 7]]
      ring

theorem ctb_bound {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (lp : 1 ≤ L)
    (small : ∀ c : ℕ, c ∣ padicValNat 2 n → c.divisors.card^L ≤ A*c) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    e.divisors.card^(7*L) ≤ (4^(2*L-1)*15*A)^7*K^(6*L+1) := by
  intro e K
  obtain ⟨d,dp,dk,high,budget⟩ := ctb_scale D large
  have ep : 0 < padicValNat 2 n := by omega
  exact ctb_rate dp lp high (ctb_transfer ep dp lp dk small budget)

#print axioms ctb_rate
#print axioms ctb_bound

end FiveSeedForest
