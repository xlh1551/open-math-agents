import Torilis53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def trfKeys : List ℕ := [151,241,373,577,631,967,1153,1291,1801,1933]
def trfBase := trfKeys.toFinset
def trfNext : Finset ℕ := {2887,3001,3343,4027,4597,4663,4831,5167,5323,5737,7207,8053,9157}

/-- Each mask represents a possible omission from the outside set. -/
def trfA : SliEntry := (tmxH50.1, trfKeys.map (fun p => p :: tlxU))

theorem trf_ready : swxReady false trfA := by
  unfold swxReady stxReady
  decide +kernel

theorem trf_filter : stxFilter false [tlxU] (stxCatalogue false [tlxU]) := by
  decide +kernel

theorem trf_rows : ∀ x ∈ stxCatalogue false [tlxU], x.1 < 2887 → x.1 ∈ trfBase := by
  decide +kernel

theorem trf_next : ∀ x ∈ stxCatalogue false [tlxU],
    x.1 < 9600 → x.1 ∉ trfBase → x.1 ∈ trfNext := by
  decide +kernel

theorem trf_size : trfBase.card = 10 ∧ ∀ p ∈ trfBase, p < 2887 := by
  decide +kernel

#print axioms trf_ready
#print axioms trf_filter
#print axioms trf_rows
#print axioms trf_next
#print axioms trf_size

end FiveSeedForest
