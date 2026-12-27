import EutremaSelect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S L : Finset ℕ}

/-- Reserve five positions for repeated bases, ten for the largest
ordinary primes and six for the shifts at 31 and 61. -/
theorem eut_budget (D : Data n S) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) :
    (∑ q ∈ csmW n S true L, branchCost q) + 21 ≤
      padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  have hb : true = true ↔ ¬4 ∣ n.factorization 11 := by simp [miss]
  have sub : csmJ n S L ⊆ crdOutside n S := sdiff_subset.trans sdiff_subset
  have hit : 2^((∑ q ∈ csmW n S true L, branchCost q)+6) ∣
      ∏ q ∈ csmJ n S L, (crdPower n q+1) := by
    rw [←prod_sdiff (eut_drop D miss sel), pow_add]
    exact mul_dvd_mul (csm_shift D true L) (csm_pair_shift D hb)
  have pay := crl_budget D sub hit
  have dis : Disjoint S L := disjoint_left.mpr fun _ sm lm => (mem_sdiff.mp (sel.1.1 lm)).2 sm
  have inside : S ∪ L ⊆ crdOutside n S \ csmJ n S L := by
    intro p h
    rcases mem_union.mp h with sm|lm
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun j => (mem_sdiff.mp (mem_sdiff.mp j).1).2 sm⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (sel.1.1 lm)).1, fun j => (mem_sdiff.mp j).2 lm⟩
  have count := card_le_card inside
  rw [card_union_of_disjoint dis, show S.card = 5 by rcases D.shape with e|e <;> rw [e] <;> decide,
    sel.2.1] at count
  omega

def eutTail : ℚ := 1 - (1/2^21 + 9/2^40)

theorem eut_far (D : Data n S) (sel : eutChosen n S L) : eutTail ≤ arnRatio L := by
  obtain ⟨x, xm, high⟩ := sel.2.2.2
  have odd (q : ℕ) (qm : q ∈ L) : q%6 = 1 := by
    obtain ⟨po, out⟩ := mem_sdiff.mp (sel.1.1 qm)
    exact (crl_plain D po out).2.2
  have low (q : ℕ) (qm : q ∈ L) : 2^21 < q := by
    have le := (mem_filter.mp (sel.2.2.1 qm)).2
    have res := odd q qm
    omega
  have first : arn_weight x ≤ 1/(2:ℚ)^21 := by
    have lo : (2:ℚ)^21+1 ≤ x := by exact_mod_cast (show 2^21+1 ≤ x from low x xm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have second (q : ℕ) (qm : q ∈ L.erase x) : arn_weight q ≤ 1/(2:ℚ)^40 := by
    have le := (mem_filter.mp (high qm)).2
    have res := odd q (mem_of_mem_erase qm)
    have lo : (2:ℚ)^40+1 ≤ q := by exact_mod_cast (show 2^40+1 ≤ q by omega)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have card : (L.erase x).card = 9 := by
    have eq := card_erase_add_one xm
    rw [sel.2.1] at eq
    omega
  have bound : (∑ q ∈ L, arn_weight q) ≤ 1/(2:ℚ)^21 + 9/2^40 := by
    rw [←add_sum_erase L arn_weight xm]
    apply add_le_add first
    apply (sum_le_sum second).trans
    rw [sum_const, card, nsmul_eq_mul]
    norm_num
  have deficit := arn_deficit L (fun q qm => lt_trans (by decide : 1 < (2:ℕ)^21) (low q qm))
  unfold eutTail arnRatio
  linarith only [deficit, bound]

theorem eut_tail (D : Data n S) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) :
    eutTail * cinPair true * arnRatio (csmW n S true L) ≤ arnRatio (crdOutside n S \ S) := by
  have pair : arnRatio (csmJ n S L) = cinPair true * arnRatio (csmW n S true L) := by
    have val : arnRatio (clvDrop true) = cinPair true := by
      norm_num [clvDrop, cinPair, arnRatio]
    rw [←val, mul_comm]
    exact (prod_sdiff (f := fun r : ℕ => (r:ℚ)/(r+1)) (eut_drop D miss sel)).symm
  have split : arnRatio (csmJ n S L) * arnRatio L =
      arnRatio (crdOutside n S \ S) := prod_sdiff sel.1.1
  rw [mul_assoc, ←pair, ←split, mul_comm eutTail]
  exact mul_le_mul_of_nonneg_left (eut_far D sel) (prod_nonneg fun _ _ => by positivity)

#print axioms eut_budget
#print axioms eut_far
#print axioms eut_tail

end FiveSeedForest
