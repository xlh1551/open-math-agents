import Ziziphus53Test

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n : ℕ} {S : Finset ℕ}

/-- Beyond this height the first ten primes force twenty-one very large
remaining primes. Every feasible prefix would then pass a second cutoff
test that the true remaining ratio and count cannot pass. -/
theorem zzp_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∏ p ∈ S, (crdPower n p+1)) ≤ 2^511705088 := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  by_contra! high
  obtain ⟨j,u,v,J,r,rep,tail,pass⟩ := zzp_transfer (k := 20) D large cost at60 high
    (by decide : 58000 ≤ 2^21) zzp_cap (by decide) (by decide) zzpFinish zzp_test
  have fail := zzp_tier D large shape ha hb high tail rep (by decide : 21 ≤ 27)
    (by decide : (239+5)*2^21 ≤ 511705088)
  exact Bool.false_ne_true (fail.symm.trans pass)

theorem zzp_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (high : 2^511705088 < ∏ p ∈ S, (crdPower n p+1)) : 61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => high.not_ge (zzp_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms zzp_complete
#print axioms zzp_raise

end FiveSeedForest
