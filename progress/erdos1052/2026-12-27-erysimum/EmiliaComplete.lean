import EmiliaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

variable {n : ℕ} {S : Finset ℕ}

theorem emi_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (six : 6 ≤ n.factorization 11) : arnRatio (clvU n S) ≤ elcU false := by
  have lo : csmExp false ≤ n.factorization 11 := by simpa [csmExp] using six
  have le : (2:ℚ)^17 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) large
  have dyadic : 1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^17 :=
    add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)
  rw [clv_split D, cin_identity D, elcU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left dyadic (by norm_num))
    (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

/-- Apply the comparison on the full set even if the pair can be removed. -/
theorem emi_373 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 53) (six : 6 ≤ n.factorization 11) :
    373 ∈ arn_terminals (clvU n S) := by
  have C : chrClosed n S (clvU n S) := by
    refine ⟨Subset.rfl, ?_⟩
    intro r rm p pm dv
    exact pm
  apply emi_forced D e false C
  · intro impossible
    cases impossible
  simpa [cinPair] using emi_upper D large six

/-- In the middle case the fixed contribution of the pair gives an extra prime. -/
theorem emi_1801 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 53) (six : 6 ≤ n.factorization 11)
    (mid : ¬4 ∣ n.factorization 11) :
    1801 ∈ arn_terminals (clvV n S true) := by
  apply emi_forced D e true (elc_closed D mid)
  · intro _ h
    exact (mem_sdiff.mp h).2 (by decide : 31 ∈ clvDrop true)
  rw [← elc_pair D mid]
  exact emi_upper D large six

theorem emi_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 53) (six : 6 ≤ n.factorization 11) :
    373 ∈ clvU n S ∧ (¬4 ∣ n.factorization 11 → 1801 ∈ clvU n S) := by
  refine ⟨(mem_filter.mp (emi_373 D large e six)).1, ?_⟩
  intro mid
  exact (mem_sdiff.mp (mem_filter.mp (emi_1801 D large e six mid)).1).1

#print axioms emi_upper
#print axioms emi_373
#print axioms emi_1801
#print axioms emi_complete

end FiveSeedForest
