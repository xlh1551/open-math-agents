import CastorEight

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- The large case has nine reserved terms. The two smaller values
-- place 17 in the selected list and reserve eight terms.
def ctlTest (t M m : ℕ) : Prop :=
  let A := M*(8*(158*41762))
  let B := 2^m*(7*(157*41761))
  cspTree t 12 [7,157,41761] 30 A B (m-5+1) = true ∧
    ∀ x ∈ ([17^4,17^12] : List ℕ),
      cspTree t 12 [17,7,157,41761] 30 (A*(x+1)) (B*x) (m-6+2) = true

instance ctlTestDec (t M m : ℕ) : Decidable (ctlTest t M m) := by
  unfold ctlTest
  dsimp only
  infer_instance

theorem ctl_table41 : ∀ P ∈ crlTable 41, ctlTest 41 P.1 P.2 := by
  decide +kernel

theorem ctl_table53 : ∀ P ∈ crlTable 53, ctlTest 53 P.1 P.2 := by
  decide +kernel

theorem ctl_table {t M m : ℕ} (ht : t=41 ∨ t=53) (pair : (M,m) ∈ crlTable t) :
    ctlTest t M m := by
  rcases ht with rfl|rfl
  · exact ctl_table41 (M,m) pair
  exact ctl_table53 (M,m) pair

#print axioms ctl_table41
#print axioms ctl_table53
#print axioms ctl_table

end FiveSeedForest
