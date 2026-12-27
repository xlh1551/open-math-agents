import ConeflowerReserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S R : Finset ℕ} {a : Bool}

def cnfTail : ℚ := 1 - 51/2^21

theorem cnf_nonneg (a : Bool) : 0 ≤ cnfTail * cinPair a := by
  cases a <;> norm_num [cnfTail, cinPair]

theorem cnf_far (size : R.card ≤ 51) (high : ∀ q ∈ R, 2^21 < q) :
    cnfTail ≤ arnRatio R := by
  have small (q : ℕ) (qm : q ∈ R) : arn_weight q ≤ 1/(2:ℚ)^21 := by
    have lo : (2:ℚ)^21+1 ≤ q := by exact_mod_cast (show 2^21+1 ≤ q from high q qm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have bound : (∑ q ∈ R, arn_weight q) ≤ (51:ℚ)/2^21 := by
    calc
      _ ≤ ∑ _q ∈ R, 1/(2:ℚ)^21 := sum_le_sum small
      _ = (R.card:ℚ)/2^21 := by rw [sum_const, nsmul_eq_mul, ←mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have deficit := arn_deficit R (fun q qm => lt_trans (by decide : 1 < (2:ℕ)^21) (high q qm))
  unfold cnfTail arnRatio
  linarith only [deficit, bound]

theorem cnf_pair (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    ∃ V ⊆ crdOutside n S \ S,
      arnRatio V = cinPair a * arnRatio (cnfW n S a) ∧
      ∀ q ∈ (crdOutside n S \ S) \ V, 2^21 < q := by
  let W := cnfW n S a
  have sub : W ⊆ crdOutside n S \ S := filter_subset _ _
  let V := if a then insert 31 (insert 61 W) else W
  refine ⟨V, ?_, ?_, ?_⟩
  · unfold V
    split_ifs with on
    · obtain ⟨_, m61, m31, _⟩ := ctn_chain D (by rw [ha.mp on]; decide)
      have out : 31 ∉ S ∧ 61 ∉ S := by
        rcases D.shape with e|e <;> rw [e] <;> decide
      exact insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨m31, out.1⟩,
        insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨m61, out.2⟩, sub⟩⟩
    exact sub
  · change arnRatio V = cinPair a * arnRatio W
    unfold V cinPair
    split_ifs with on
    · have no31 : 31 ∉ W := fun h => ((cnf_mem h).2.2.2 on).1 rfl
      have no61 : 61 ∉ W := fun h => ((cnf_mem h).2.2.2 on).2 rfl
      unfold arnRatio
      rw [prod_insert (by simp [no31] : 31 ∉ insert 61 W), prod_insert no61]
      push_cast
      ring
    rw [one_mul]
  intro q qm
  obtain ⟨here, miss⟩ := mem_sdiff.mp qm
  obtain ⟨po, out⟩ := mem_sdiff.mp here
  have ge : 2^21 ≤ q := by
    by_contra! small
    have skip (on : a = true) : q ≠ 31 ∧ q ≠ 61 := by
      simp only [V, if_pos on, mem_insert, not_or] at miss
      exact ⟨miss.1, miss.2.1⟩
    have qw : q ∈ W := mem_filter.mpr ⟨here, small, skip⟩
    apply miss
    unfold V
    split_ifs
    · exact mem_insert_of_mem (mem_insert_of_mem qw)
    exact qw
  have res := (crl_plain D po out).2.2
  omega

theorem cnf_tail (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cnfTail * cinPair a * arnRatio (cnfW n S a) ≤ arnRatio (crdOutside n S \ S) := by
  obtain ⟨V, sub, eq, high⟩ := cnf_pair D ha
  have size : ((crdOutside n S \ S) \ V).card ≤ 51 :=
    (card_le_card (sdiff_subset.trans sdiff_subset)).trans
      ((crd_range D).2.1.trans (cnf_cap D cost))
  have split : arnRatio ((crdOutside n S \ S) \ V) * arnRatio V =
      arnRatio (crdOutside n S \ S) := prod_sdiff sub
  rw [mul_assoc, ←eq, ←split]
  exact mul_le_mul_of_nonneg_right (cnf_far size high) (prod_nonneg fun _ _ => by positivity)

#print axioms cnf_nonneg
#print axioms cnf_far
#print axioms cnf_pair
#print axioms cnf_tail

end FiveSeedForest
