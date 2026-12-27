import CosmosReserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S R L : Finset ℕ} {b : Bool}

def csmTail : ℚ := 1 - 5/2^19

theorem csm_nonneg (a : Bool) : 0 ≤ csmTail * cinPair a := by
  cases a <;> norm_num [csmTail, cinPair]

theorem csm_far (size : R.card ≤ 5) (high : ∀ q ∈ R, 2^19 < q) :
    csmTail ≤ arnRatio R := by
  have small (q : ℕ) (qm : q ∈ R) : arn_weight q ≤ 1/(2:ℚ)^19 := by
    have lo : (2:ℚ)^19+1 ≤ q := by exact_mod_cast (show 2^19+1 ≤ q from high q qm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have bound : (∑ q ∈ R, arn_weight q) ≤ (5:ℚ)/2^19 := by
    calc
      _ ≤ ∑ _q ∈ R, 1/(2:ℚ)^19 := sum_le_sum small
      _ = (R.card:ℚ)/2^19 := by rw [sum_const, nsmul_eq_mul, ←mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have deficit := arn_deficit R (fun q qm => lt_trans (by decide : 1 < (2:ℕ)^19) (high q qm))
  unfold csmTail arnRatio
  linarith only [deficit, bound]

theorem csm_pair (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    arnRatio (csmJ n S L) = cinPair b * arnRatio (csmW n S b L) := by
  have val : arnRatio (clvDrop b) = cinPair b := by
    cases b <;> norm_num [clvDrop, cinPair, arnRatio]
  rw [←val, mul_comm]
  exact (prod_sdiff (f := fun r : ℕ => (r:ℚ)/(r+1)) (csm_drop D hb roots)).symm

theorem csm_tail (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    csmTail * cinPair b * arnRatio (csmW n S b L) ≤ arnRatio (crdOutside n S \ S) := by
  have sub : L ⊆ crdOutside n S \ S := fun q h =>
    mem_sdiff.mpr ⟨(roots.2 q h).1, (roots.2 q h).2.1⟩
  have size : L.card ≤ 5 := by rw [roots.1]; split <;> decide
  have high (q : ℕ) (qm : q ∈ L) : 2^19 < q := by
    obtain ⟨m, out, ge, _⟩ := roots.2 q qm
    have res := (crl_plain D m out).2.2
    omega
  have split : arnRatio (csmJ n S L) * arnRatio L =
      arnRatio (crdOutside n S \ S) := prod_sdiff sub
  rw [mul_assoc, ←csm_pair D hb roots, ←split, mul_comm csmTail]
  exact mul_le_mul_of_nonneg_left (csm_far size high) (prod_nonneg fun _ _ => by positivity)

#print axioms csm_nonneg
#print axioms csm_far
#print axioms csm_pair
#print axioms csm_tail

end FiveSeedForest
