import DiasciaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ}

/-- Test the hypothesis that 373 is absent by raising its price on both
sides of the joint comparison. Leave every binary A factor unchanged. -/
def dmlB (p : ℕ) : ℚ :=
  if p = 373 then 1001/1000 * cwlB p else cwlB p

theorem dml_unit (p : ℕ) : 0 < dmlB p ∧ dmlB p ≤ 1 := by
  by_cases h : p = 373
  · subst p
    decide +kernel
  rw [dmlB, if_neg h]
  exact cwl_unit p

theorem dml_base (D : Data n S) :
    1001/1000 * cwlBase S true ≤ ∏ q ∈ cwlZ S true, dmlB q := by
  have hit : 373 ∈ cwlZ S true := by
    refine mem_filter.mpr ⟨?_, fun _ _ => Or.inr rfl⟩
    unfold ctoZ ctoSelect
    split <;> decide +kernel
  have same : (∏ q ∈ (cwlZ S true).erase 373, dmlB q) =
      ∏ q ∈ (cwlZ S true).erase 373, cwlB q :=
    prod_congr rfl fun _ qm => if_neg (mem_erase.mp qm).1
  apply le_trans (mul_le_mul_of_nonneg_left (cwl_baseline D true) (by norm_num : (0:ℚ) ≤ 1001/1000))
  rw [←mul_prod_erase _ cwlB hit, ←mul_prod_erase _ dmlB hit, same, dmlB, if_pos rfl, mul_assoc]

theorem dml_other (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ clvU n S) (qm : q ∈ clvU n S) (el : cisEligible S q)
    (hit : cwlKey true q = 373) :
    dmlB 373 ≤ ctiY false q ∧ dmlB 373 ≤ cwlB q := by
  obtain ⟨ne, dv⟩ := cwl_hits hit
  have miss := clv_eleven D large (ha.mp rfl) qm ne
  have le : dmlB 373 ≤ 999/1000 := by decide +kernel
  rcases cto_hit D el with small|big
  · rw [shape] at small
    have cert : ∀ p ∈ ctoFiftyThree, p ≠ 43 → p ≠ 373 → 11 ∣ p+1 → ¬11^2 ∣ p+1 →
        (999:ℚ)/1000 ≤ ctiY false p ∧ (999:ℚ)/1000 ≤ cwlB p := by decide +kernel
    obtain ⟨left,right⟩ := cert q (List.mem_toFinset.mp small) ne (fun e => out (e ▸ qm)) dv miss
    exact ⟨le.trans left, le.trans right⟩
  rw [cwl_default big]
  exact ⟨le.trans (le_trans (by norm_num) (cwl_far big)), (dml_unit _).2⟩

theorem dml_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ clvU n S) (h : q ∈ cedPaid n S) :
    dmlB (cwlKey true q) * cwlA (cwlKey true q) ≤ ctiY false q := by
  by_cases hit : cwlKey true q = 373
  · rw [hit]
    apply le_trans _ (dml_other D large ha shape out (ced_anchor n S (ctr_member h))
      (cis_left D h) hit).1
    exact mul_le_of_le_one_right (dml_unit _).1.le (min_le_left _ _)
  rw [dmlB, if_neg hit]
  exact cwl_binary D large ha h

theorem dml_paid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ clvU n S) (closed : chrClosed n S (csmW n S true L))
    (h : q ∈ ctoPaid n S true L) :
    dmlB (cwlKey true q) ≤ cynPrice q := by
  by_cases hit : cwlKey true q = 373
  · rw [hit]
    have el := cyp_right D closed h
    have qm := csm_sub D true L (mem_filter.mp (mem_filter.mp h).1).1
    apply le_trans (dml_other D large ha shape out qm el hit).2
    have step : cwlB q ≤ ctiFactor true q := by
      rcases cto_hit D el with mem|big
      · exact cwl_paid mem
      rw [cwl_default big]
      exact cti_tail el.2.1 (by omega)
    unfold cynPrice
    split
    · exact step
    exact le_min (cwl_unit _).2 step
  rw [dmlB, if_neg hit]
  exact cyn_paid D large ha closed h

theorem dml_joint (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ clvU n S) (closed : chrClosed n S (csmW n S true L)) :
    1001/1000 * cwlBase S true ≤ (∏ q ∈ cedPaid n S, dmlB (cwlKey true q)) *
      (∏ q ∈ ctoPaid n S true L, cynPrice q) := by
  let U := cedPaid n S ∪ ctoPaid n S true L
  let Z := U.image (cwlKey true)
  have ordinary (q : ℕ) (h : q ∈ U) : q ∈ clvU n S := by
    rcases mem_union.mp h with left|right
    · exact ced_anchor n S (ctr_member left)
    exact csm_sub D true L (mem_filter.mp (mem_filter.mp right).1).1
  have inj : Set.InjOn (cwlKey true) ↑U := fun q qm r rm =>
    cwl_inj D large ha (ordinary q qm) (ordinary r rm)
  have eligible (q : ℕ) (h : q ∈ U) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D left
    exact cyp_right D closed right
  calc
    _ ≤ ∏ q ∈ cwlZ S true, dmlB q := dml_base D
    _ = ∏ q ∈ cwlZ S true ∪ Z, dmlB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      obtain ⟨p, pm, rfl⟩ := mem_image.mp ((mem_union.mp qm).resolve_left miss)
      have far := (cwl_hit D true (eligible p pm)).resolve_left miss
      rw [dmlB, if_neg (by omega), cwl_default far]
    _ ≤ ∏ q ∈ Z, dmlB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (dml_unit q).1.le) (fun q _ _ => (dml_unit q).2)
    _ = ∏ q ∈ U, dmlB (cwlKey true q) := prod_image inj
    _ ≤ _ := by
      unfold U
      rw [prod_union (cto_paid_disjoint n S true L)]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod (fun _ _ => (dml_unit _).1.le)
          (fun _ h => dml_paid D large ha shape out closed h))
        (prod_nonneg fun _ _ => (dml_unit _).1.le)

#print axioms dml_unit
#print axioms dml_base
#print axioms dml_other
#print axioms dml_binary
#print axioms dml_paid
#print axioms dml_joint

end FiveSeedForest
