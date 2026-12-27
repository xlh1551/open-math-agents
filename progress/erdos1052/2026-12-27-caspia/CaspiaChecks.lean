import CaspiaOptions

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




-- Each table has 31 possible starting pairs. Check the literal lists
-- consumed by crl_start so that no translation of the rows is needed.
theorem csp_table53 : ∀ P ∈ crlTable 53,
    cspTree 53 10 [] 1 P.1 (2^P.2) P.2 = true := by
  decide +kernel

theorem csp_table41 : ∀ P ∈ crlTable 41,
    cspTree 41 10 [] 1 P.1 (2^P.2) P.2 = true := by
  decide +kernel

#print axioms csp_table53
#print axioms csp_table41

end FiveSeedForest
