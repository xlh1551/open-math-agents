import ComfreyComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k p : ℕ} {S W : Finset ℕ}

/-- Every ordinary prime in the multiplier exceeds the least child.
Equality would put the square of that child into the parent shift. -/
theorem cnf_strict (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ x ∈ W, x ∣ r+1 → q ≤ x)
    (pr : p.Prime) (ne : p ≠ 2) (out : p ∉ S) (hit : p ∣ k) : q < p := by
  have dv : p ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right hit _
  have le := least p (chr_child D C rm pr ne out dv) dv
  apply lt_of_le_of_ne le
  intro same
  apply clv_once D C rm qm
  rw [eq, pow_two]
  exact mul_dvd_mul_left _ (same.symm ▸ hit)

theorem cnf_tests (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ x ∈ W, x ∣ r+1 → q ≤ x) :
    (k = 62 → q < 31) ∧ (k = 74 → q < 37) ∧ (k = 86 → q < 43) := by
  have out : 31 ∉ S ∧ 37 ∉ S ∧ 43 ∉ S := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact cnf_strict D C rm qm eq least (by norm_num) (by decide) out.1 (by rw [h]; decide)
  · exact cnf_strict D C rm qm eq least (by norm_num) (by decide) out.2.1 (by rw [h]; decide)
  exact cnf_strict D C rm qm eq least (by norm_num) (by decide) out.2.2 (by rw [h]; decide)

#print axioms cnf_strict
#print axioms cnf_tests

end FiveSeedForest
