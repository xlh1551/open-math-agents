import BaptisiaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n n' p t x : ℕ} {S : Finset ℕ}

-- The largest prime t of the starting index may be strictly smaller.
-- This last use of arn_power costs one extra unit in the cubic estimate
-- and two in the fifth-power estimate.
theorem bap_top {P T K : ℕ} (low : P≤T) (high : T≤K)
    (three : x^3≤8*3^(T-P)) (five : (x+1)^5≤3^5*4^(T-P)) :
    let a := x*(1+(K-T))
    a^3≤8*3^(K-P+1) ∧ a^5≤3^5*4^(K-P+2) := by
  let k := 1+(K-T)
  change (x*k)^3≤_ ∧ (x*k)^5≤_
  constructor
  · rw [mul_pow]
    apply (Nat.mul_le_mul three (bap_cubic k)).trans
    rw [mul_assoc,←pow_add,show T-P+k=K-P+1 by unfold k;omega]
  rw [mul_pow]
  have bound := (Nat.pow_le_pow_left (Nat.le_succ x) 5).trans five
  apply (Nat.mul_le_mul bound (bap_fifth k)).trans
  rw [mul_assoc,←pow_add,show T-P+(k+1)=K-P+2 by unfold k;omega]

theorem bap_outer (D : Data n S) (seed : ArnSeed n S n') (big : 13≤t)
    (dv : t∣n') (high : ∀ q : ℕ,q.Prime → q∣n' → q≤t)
    (paid : arnCost n S p≤arnCost n S t)
    (xp : 2≤x) (size : t^2≤p^x)
    (three : x^3≤8*3^(arnCost n S t-arnCost n S p))
    (five : (x+1)^5≤3^5*4^(arnCost n S t-arnCost n S p)) :
    let d := arnCost n S n'-arnCost n S p
    ∃ a : ℕ,2≤a ∧ n'^2≤p^a ∧ a^3≤8*3^(d+1) ∧ a^5≤3^5*4^(d+2) := by
  intro d
  let k := 1+(arnCost n S n'-arnCost n S t)
  have mono := arn_cost_div seed dv
  have both := bap_top paid mono three five
  refine ⟨x*k,xp.trans (Nat.le_mul_of_pos_right _ (by unfold k;omega)),?_,both⟩
  have step : n'≤t^k := arn_power D seed big dv high
  calc
    _ ≤ (t^k)^2 := Nat.pow_le_pow_left step _
    _ = (t^2)^k := by rw [←pow_mul,←pow_mul,mul_comm k 2]
    _ ≤ (p^x)^k := Nat.pow_le_pow_left size _
    _ = _ := (pow_mul p x k).symm

#print axioms bap_top
#print axioms bap_outer

end FiveSeedForest
