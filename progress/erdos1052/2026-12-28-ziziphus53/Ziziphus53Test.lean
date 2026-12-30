import Ziziphus53Tier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

def zzpFinish : NglFinish := fun j u v _ => olvTier 58000 j u v 21 239

theorem zzp_cap :
    (nrxU false tmxH50.1 / arnRatio trfBase).den * (2^21)^(37-20) ≤ 2^476 := by
  decide +kernel

theorem zzp_test : zzpRoot (olvWrap false tmxH50.1 zzpFinish) (20+1) (2^21) = true := by
  decide +kernel

#print axioms zzp_cap
#print axioms zzp_test

end FiveSeedForest
