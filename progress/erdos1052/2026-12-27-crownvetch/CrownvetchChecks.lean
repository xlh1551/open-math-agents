import CrownvetchVectors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- The only flag pairs (a,b) are (true,true), (false,true), (false,false).
set_option maxHeartbeats 200000000 in
theorem crw_check {t : ℕ} (ht : t = 41 ∨ t = 53) (a b : Bool)
    (valid : a = true → b = true) :
    ∀ v ∈ cmvVectors 9, ¬ crwValid t a b v := by
  have comb : a = false ∧ b = false ∨ a = false ∧ b = true ∨ a = true ∧ b = true := by
    cases a <;> cases b <;> simp_all
  rcases ht with rfl|rfl <;> rcases comb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

#print axioms crw_check

end FiveSeedForest
