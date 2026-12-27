import AvenaList
import AvenaPrune

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_from_list {xs : List ℕ} {A : Finset ℕ} {z k fuel : ℕ} (eq : xs.toFinset=A)
    (check : avnListTree fuel b (z,xs,k)=true) : AvnDead b (z,A,k) := by
  subst A
  intro p S T r w d C st
  exact avn_list_live C st fuel check

#print axioms avn_from_list

end FiveSeedForest
