import CanterburyRate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem ctb_general (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (L : ℕ) (lp : 1 ≤ L) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    e.divisors.card^(7*L) ≤ (4^(2*L-1)*15*L^(L*2^L))^7*K^(6*L+1) := by
  have ep : 0 < padicValNat 2 n := by omega
  exact ctb_bound D large lp (A:=L^(L*2^L))
    (fun _ dv => ctb_small lp (Nat.pos_of_dvd_of_pos dv ep))

theorem ctb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    e.divisors.card^28 ≤ 30^28*K^25 := by
  intro e K
  have bound := ctb_bound D large (L:=4) (A:=3) (by decide) (fun _ dv => ctb_four D dv)
  exact bound.trans (Nat.mul_le_mul_right (K^25) (by decide : ((4:ℕ)^7*15*3)^7 ≤ 30^28))

#print axioms ctb_general
#print axioms ctb_complete

end FiveSeedForest
