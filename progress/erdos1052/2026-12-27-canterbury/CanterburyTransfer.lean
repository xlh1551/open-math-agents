import CanterburyCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b c d p v K L A : ℕ} {S : Finset ℕ}

theorem ctb_transfer (ep : 0 < e) (dp : 1 ≤ d) (lp : 1 ≤ L) (dk : d ≤ 2*K)
    (small : ∀ c : ℕ, c ∣ e → c.divisors.card^L ≤ A*c)
    (budget : ∀ b E : ℕ, e = b*E → cltCut d ≤ b → d*E.divisors.card ≤ 2*K) :
    d^(L-1)*e.divisors.card^L ≤ 4^L*15*A*K^L := by
  obtain ⟨c, E, dc, low, split, count⟩ := ctb_cut ep dp
  have room : d*E.divisors.card ≤ 2*K := by
    rcases split with rfl|⟨b, eq, hi⟩
    · rw [Nat.divisors_one, card_singleton, mul_one]
      exact dk
    exact budget b E eq hi
  have product : d*e.divisors.card ≤ 4*K*c.divisors.card := calc
    _ ≤ d*(2*c.divisors.card*E.divisors.card) := Nat.mul_le_mul_left _ count
    _ = 2*c.divisors.card*(d*E.divisors.card) := by ring
    _ ≤ 2*c.divisors.card*(2*K) := Nat.mul_le_mul_left _ room
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  calc
    _ = (d*e.divisors.card)^L := by
      rw [←mul_assoc, ←pow_succ', Nat.sub_add_cancel lp, mul_pow]
    _ ≤ (4*K*c.divisors.card)^L := Nat.pow_le_pow_left product _
    _ = 4^L*K^L*c.divisors.card^L := by rw [mul_pow, mul_pow]
    _ ≤ 4^L*K^L*(A*(15*d)) := Nat.mul_le_mul_left _
      ((small c dc).trans (Nat.mul_le_mul_left _ low.le))
    _ = _ := by ring

#print axioms ctb_transfer

end FiveSeedForest
