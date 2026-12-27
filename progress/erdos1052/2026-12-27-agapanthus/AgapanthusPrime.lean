import AgapanthusOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

def agpE : ℕ := 538133378408637623909874275652442426762318642862288745315570432940132991327675821755052389717706322219127828309864045890050689684976185702006912434665423696694635295663117519307424103402394407462920521657402322560859074035918490716348210682154682239744447319876320980976425166462557526930002941575805534209
def agpZ : ℕ := 80271641900070317675468655862955828005412177130230449621618441272176264116422323697523405857011346422271490200900065566222829996425318461282295732746921

theorem agp_power :
    adoPow 7 agpE 1015 (agpZ*2^510)=agpE-1 := by decide +kernel

theorem agp_cert : agpE.Prime := by
  have hit := ado_pow 7 agpE (by decide +kernel : agpZ*2^510<2^1015)
  rw [agp_power] at hit
  exact agp_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) hit.symm

theorem agp_size : 2^1015+1024≤agpE ∧ agpE<2^1016 ∧ agpE%6=1 ∧ agpE=agpZ*2^511+1 := by
  decide +kernel

#print axioms agp_power
#print axioms agp_cert
#print axioms agp_size

end FiveSeedForest
