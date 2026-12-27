import TracheliumBudget

open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem tcl_standard (R : ℕ) (h : 31+(7*R+8)/9<R) :
    ∃ A K, TClBudget R (23*R/5) R (3*R) A K ((7*R+8)/9) := by
  have hR : 144≤R := by omega
  refine ⟨23*R/10-5-(R-144)/80, (7*R+9)/10+5+(R-144)/80, (R-144)/80, hR, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem tcl_wide (R : ℕ) (h : 31+(44*R+44)/45<R) :
    ∃ A K, TClBudget R (141*R/25) (7*R/5) (93*R/25) A K ((44*R+44)/45) := by
  have hR : 1440≤R := by omega
  refine ⟨141*R/50-5-(R-144)/80, (9*R+9)/10+5+(R-144)/80, (R-144)/80, by omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms tcl_standard
#print axioms tcl_wide

end FiveSeedForest
