import BartoniaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n c p t x : ℕ} {S : Finset ℕ}

theorem bto_top {P T K : ℕ} (low : P≤T) (high : T≤K)
    (bound : (x+1)^6≤3^6*3^(T-P)) :
    (x*(1+(K-T)))^6≤65*3^(K-P+7) := by
  let k := 1+(K-T)
  have lim := (Nat.pow_le_pow_left (Nat.le_succ x) 6).trans bound
  calc
    _ = x^6*k^6 := mul_pow _ _ _
    _ ≤ (3^6*3^(T-P))*(65*3^k) := Nat.mul_le_mul lim (bto_outer k)
    _ = 65*(3^6*3^(T-P)*3^k) := by ring
    _ = _ := by rw [←pow_add,←pow_add,show 6+(T-P)+k=K-P+7 by unfold k;omega]

theorem bto_finish (D : Data n S) (seed : ArnSeed n S c) (big : 13≤t)
    (dv : t∣c) (high : ∀ q : ℕ,q.Prime → q∣c → q≤t)
    (paid : arnCost n S p≤arnCost n S t) (xp : 2≤x) (size : t^2≤p^x)
    (six : (x+1)^6≤3^6*3^(arnCost n S t-arnCost n S p)) :
    ∃ a : ℕ,2≤a ∧ c^2≤p^a ∧ a^6≤65*3^(arnCost n S c-arnCost n S p+7) := by
  let k := 1+(arnCost n S c-arnCost n S t)
  have mono := arn_cost_div seed dv
  refine ⟨x*k,xp.trans (Nat.le_mul_of_pos_right _ (by unfold k;omega)),?_,bto_top paid mono six⟩
  have step : c≤t^k := arn_power D seed big dv high
  calc
    _ ≤ (t^k)^2 := Nat.pow_le_pow_left step _
    _ = (t^2)^k := by rw [←pow_mul,←pow_mul,mul_comm k 2]
    _ ≤ (p^x)^k := Nat.pow_le_pow_left size _
    _ = _ := (pow_mul p x k).symm

#print axioms bto_top
#print axioms bto_finish

end FiveSeedForest
