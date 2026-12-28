import Kerria53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n h k : ℕ} {S X P : Finset ℕ} {b : Bool}

noncomputable def kdnOutside (n : ℕ) (S : Finset ℕ) (b : Bool) :=
  (crdOutside n S \ S) \ clvDrop b

noncomputable def kdnM (n : ℕ) (S : Finset ℕ) :=
  padicValNat 2 n + 1 - charge (sourceForest n S 2) 2

noncomputable def kdnU (n : ℕ) (S : Finset ℕ) (b : Bool) :=
  ecpU b (kdnM n S) (aubOdd S (sourceForest n S 2))

/-- An arbitrary selection is charged exactly. The rest pay at least one
each, including the five repeated bases. -/
theorem kdn_budget (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sub : X ⊆ kdnOutside n S b) :
    (∑ p ∈ X, branchCost p) + (if b then 6 else 0) +
      (5 + (kdnOutside n S b \ X).card) ≤ kdnM n S := by
  let J := X ∪ clvDrop b
  let P := kdnOutside n S b \ X
  have plain : X ⊆ crdOutside n S \ S := sub.trans sdiff_subset
  have drop : clvDrop b ⊆ crdOutside n S \ S := (ecp_drop D hb).trans sdiff_subset
  have inc : J ⊆ crdOutside n S \ S := union_subset plain drop
  have dis : Disjoint X (clvDrop b) :=
    disjoint_left.mpr fun _ m => (mem_sdiff.mp (sub m)).2
  have shift : 2^(∑ p ∈ X, branchCost p) ∣ ∏ p ∈ X, (crdPower n p+1) := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro p pm
    obtain ⟨po, away⟩ := mem_sdiff.mp (plain pm)
    rw [(crl_plain D po away).1]
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr le_rfl
  have paid : 2^((∑ p ∈ X, branchCost p) + (if b then 6 else 0)) ∣
      ∏ p ∈ J, (crdPower n p+1) := by
    unfold J
    rw [prod_union dis, pow_add]
    exact mul_dvd_mul shift (csm_pair_shift D hb)
  have rest : P ⊆ crdOutside n S \ S := sdiff_subset.trans sdiff_subset
  have left : S ∪ P ⊆ crdOutside n S \ J := by
    intro p pm
    rcases mem_union.mp pm with sm|m
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun jm => (mem_sdiff.mp (inc jm)).2 sm⟩
    obtain ⟨om, miss⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (rest m)).1, fun jm =>
      (mem_union.mp jm).elim miss (mem_sdiff.mp om).2⟩
  have sep : Disjoint S P := disjoint_left.mpr fun _ sm pm => (mem_sdiff.mp (rest pm)).2 sm
  have size := card_le_card left
  have five : S.card = 5 := by rcases D.shape with e|e <;> rw [e] <;> decide
  rw [card_union_of_disjoint sep, five] at size
  exact (Nat.add_le_add_left size _).trans (crl_budget D (inc.trans sdiff_subset) paid)

/-- Repartition the outside ratio without requiring a cutoff or closure of X. -/
theorem kdn_ratio (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b) :
    arnRatio X * arnRatio (kdnOutside n S b \ X) =
      kdnU n S b * ∏ s ∈ cynH S b, cinGain (crdPower n s) := by
  have big : deuBig n S ⊆ kdnOutside n S b := by
    intro p pm
    exact mem_sdiff.mpr ⟨(mem_filter.mp pm).1, fun m => (mem_sdiff.mp (ecp_drop D hb m)).2 pm⟩
  have small : kdnOutside n S b \ deuBig n S = csmW n S b (deuBig n S) := by
    ext p
    simp only [kdnOutside, csmW, csmJ, mem_sdiff]
    exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)
  have split : arnRatio (kdnOutside n S b \ deuBig n S) * arnRatio (deuBig n S) =
      arnRatio (kdnOutside n S b) := prod_sdiff big
  rw [small] at split
  rw [mul_comm, show arnRatio (kdnOutside n S b \ X) * arnRatio X =
      arnRatio (kdnOutside n S b) from prod_sdiff sub, ←split]
  exact ecp_ratio D ha hb

theorem kdn_positive (D : Data n S) (b : Bool) : 0 < kdnU n S b := by
  have pos : 0 < aubOdd S (sourceForest n S 2) :=
    lt_of_lt_of_le (by positivity) (crs_limits D _).1
  unfold kdnU ecpU
  split <;> positivity

theorem kdn_interval (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sub : X ⊆ kdnOutside n S b) :
    kdnU n S b < arnRatio X ∧
    arnRatio X * arnRatio (kdnOutside n S b \ X) ≤ kdnU n S b * (1+1/2^500) := by
  have up := kdn_positive D b
  have eq := kdn_ratio D ha hb sub
  obtain ⟨strict, upper⟩ := ecp_gain D large hb
  have nn : 0 ≤ arnRatio X := prod_nonneg fun _ _ => by positivity
  refine ⟨?_, eq.le.trans (mul_le_mul_of_nonneg_left upper up.le)⟩
  exact (lt_mul_of_one_lt_right up strict).trans_le
    (eq.symm.le.trans (mul_le_of_le_one_right nn (arn_upper _)))

/-- Cancel the exact shifted product of X first. The integer coefficient
on the right is the reduced denominator of the resulting rational. -/
theorem kdn_cancel (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sub : X ⊆ kdnOutside n S b) :
    let P := kdnOutside n S b \ X
    ∃ A : ℕ, A * (∏ p ∈ cynH S b ∪ P, (crdPower n p+1)) =
      (kdnU n S b / arnRatio X).den * ∏ p ∈ cynH S b ∪ P, crdPower n p := by
  intro P
  let H := cynH S b
  let F := fun p => cinGain (crdPower n p)
  have up := kdn_positive D b
  have rp := up.trans (kdn_interval D large ha hb sub).1
  have eq := kdn_ratio D ha hb sub
  have rest : P ⊆ crdOutside n S \ S := sdiff_subset.trans sdiff_subset
  have inc : H ∪ P ⊆ crdOutside n S := union_subset ((cyn_sub S b).trans (crd_cover D))
    (rest.trans sdiff_subset)
  have dis : Disjoint H P := disjoint_left.mpr fun _ hm pm =>
    (mem_sdiff.mp (rest pm)).2 (cyn_sub S b hm)
  have cancel : (∏ p ∈ P, F p) * arnRatio P = 1 := by
    unfold arnRatio
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p pm
    obtain ⟨po, out⟩ := mem_sdiff.mp (rest pm)
    obtain ⟨same, pr, _⟩ := crl_plain D po out
    have pos := pr.pos
    unfold F cinGain
    rw [same]
    field_simp
  apply ecp_integer (div_pos up rp) _ _ (fun _ pm => crd_pos n (inc pm))
  change kdnU n S b / arnRatio X * (∏ p ∈ H ∪ P, F p) = 1
  rw [prod_union dis, ←mul_assoc, div_mul_eq_mul_div, ←eq, mul_div_cancel_left₀ _ rp.ne', mul_comm]
  exact cancel

theorem kdn_denominator (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (cap : (kdnU n S b / arnRatio X).den ≤ 2^h) (fit : kdnFits h k) :
    k < (kdnOutside n S b \ X).card := by
  obtain ⟨A, eq⟩ := kdn_cancel D large ha hb sub
  have core : {17,19,53,79} ⊆ cynH S b := by rw [shape]; cases b <;> decide
  exact kdn_count D large shape (cyn_sub S b) core (sdiff_subset.trans sdiff_subset)
    (Rat.den_pos _) eq cap fit

#print axioms kdn_budget
#print axioms kdn_ratio
#print axioms kdn_positive
#print axioms kdn_interval
#print axioms kdn_cancel
#print axioms kdn_denominator

end FiveSeedForest
