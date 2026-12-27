import CanterburyTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem ctb_scale (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2*K ∧ K < 4^7*d^7 ∧
      ∀ b E : ℕ, e = b*E → cltCut d ≤ b → d*E.divisors.card ≤ 2*K := by
  intro e K
  have floor : 3 ≤ K := (avn_complete D large).1
  by_cases start : 128 ≤ K
  · let d := clnScale K
    obtain ⟨dp,low,high⟩ := cln_budget start
    change 128*d^7 ≤ K at low
    change 1 ≤ d at dp
    have le : d ≤ d^7 := by
      simpa only [pow_one] using Nat.pow_le_pow_right dp (by decide : 1 ≤ 7)
    refine ⟨d,dp,by omega,high,?_⟩
    intro b E split hi
    have price : d*(E.divisors.card-1) ≤ K+16*d^7 := (cnn_complete D split hi).2
    have sub := Nat.mul_le_mul_left d (show E.divisors.card ≤ E.divisors.card-1+1 by omega)
    rw [Nat.mul_succ] at sub
    omega
  refine ⟨1,le_rfl,by omega,by norm_num;omega,?_⟩
  intro b E split hi
  have cnt : E.divisors.card ≤ K+1 := (cnn_complete D split hi).1
  omega

#print axioms ctb_scale

end FiveSeedForest
