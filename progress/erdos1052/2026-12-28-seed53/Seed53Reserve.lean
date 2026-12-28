import Scilla53Complete
import EdraianthusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S L : Finset ℕ} {b : Bool}

/-- The strict binary price saves a bit at cost fourteen. -/
theorem sdq_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 14) :
    kdnM n S ≤ 88 := by
  have hi := (crs_limits D (sourceForest n S 2)).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < 79) cost)
  have low : 2 * 2^(kdnM n S) < 3 * aubOdd S (sourceForest n S 2) := chv_lower D
  have gap : 3 * 79^14 < 2 * 2^89 := by decide +kernel
  have lt : 2^(kdnM n S) < 2^89 := by omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp lt)

/-- Use a non-dyadic cutoff for the eleventh prime. Together with
the ten larger primes this retains the original price at exponent 23. -/
theorem sdq_ranks (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 14) :
    11 ≤ ((crdOutside n S \ S).filter fun q => 786432 ≤ q).card ∧
    10 ≤ (eucBig n S 39).card := by
  let a := decide (n.factorization 11 = 2)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have small := cost.trans (by decide : 14 ≤ 22)
  have hb := kdn_branch D large shape small ha
  have cap := sdq_cap D cost
  have sub : ∅ ⊆ kdnOutside n S a := empty_subset _
  have budget := kdn_budget D hb sub
  rw [sdiff_empty, sum_empty] at budget
  have count : (kdnOutside n S a \ ∅).card ≤ 83 := by rw [sdiff_empty]; omega
  have size : (kdnU n S a / arnRatio ∅).den * 786432^(83-10) ≤ 2^1518 := by
    rw [show arnRatio ∅ = 1 from prod_empty, div_one]
    exact (Nat.mul_le_mul_right _ (kdn_initial a cap (by decide))).trans (by decide +kernel)
  have eleven := kdn_large (k := 10) (h := 1518) D large shape ha hb sub count
    (by decide : 0 < 786432) size (by unfold kdnFits; decide +kernel)
  rw [sdiff_empty] at eleven
  have ten := kdn_reserve (k := 9) (t := 39) D large shape small ha cap
    (by decide) (by unfold kdnFits; decide +kernel)
  exact ⟨eleven.trans_le (card_le_card (filter_subset_filter _ sdiff_subset)),
    ten.trans_le (card_le_card (filter_subset_filter _ sdiff_subset))⟩

theorem sdq_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 14) :
    ∃ L, hthChosen n S 11 19 L ∧ hthTail 11 23 ≤ arnRatio L := by
  let V := crdOutside n S \ S
  obtain ⟨eleven,ten⟩ := sdq_ranks D large shape cost
  have room : 11 ≤ V.card := eleven.trans (card_le_card (filter_subset _ _))
  obtain ⟨R,top,size⟩ := eut_top (V := V) (k := 10) (by omega)
  obtain ⟨x,xm,more⟩ := eut_extend top (by omega)
  have ne := (mem_sdiff.mp xm).2
  let L := insert x R
  have card : L.card = 11 := by unfold L; rw [card_insert_of_notMem ne,size]
  have inc : R ⊆ L := subset_insert x R
  have first : L ⊆ V.filter fun q => 786432 ≤ q := eut_high more (card.le.trans eleven)
  have high : L ⊆ eucBig n S 19 := by
    intro q qm
    obtain ⟨inside,big⟩ := mem_filter.mp (first qm)
    exact mem_filter.mpr ⟨inside,(by decide : 2^19 ≤ 786432).trans big⟩
  have last : R ⊆ eucBig n S 39 := eut_high top (size.le.trans ten)
  have total : (L \ R).card + R.card = L.card := card_sdiff_add_card_eq_card inc
  have lo : nrxPart 786432 ^ 1 ≤ arnRatio (L \ R) :=
    ecp_coarse (by omega) fun q qm => (mem_filter.mp (first (mem_sdiff.mp qm).1)).2
  have hi : nrxPart (2^39) ^ 10 ≤ arnRatio R :=
    ecp_coarse size.le fun q qm => (mem_filter.mp (last qm)).2
  have split : arnRatio (L \ R) * arnRatio R = arnRatio L := prod_sdiff inc
  have cmp : hthTail 11 23 ≤ nrxPart 786432 ^ 1 * nrxPart (2^39) ^ 10 := by decide +kernel
  exact ⟨L,⟨more,card,high⟩,cmp.trans ((mul_le_mul lo hi (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le)⟩

/-- Apply the lower bound on the product of the chosen factors directly. -/
theorem sdq_price {a z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sel : hthChosen n S 11 19 L) (far : hthTail 11 23 ≤ arnRatio L) (rate : 1 ≤ a)
    (bound : z ≤ a^(∑ q ∈ csmW n S b L, branchCost q) * arnRatio (csmW n S b L)) :
    let r := csmRatio (kdnM n S) (aubOdd S (sourceForest n S 2))
    a^(if b then 22 else 16) * (hthTail 11 23 * cinPair b * (r*z)) ≤
      a^(kdnM n S) * csmU b := by
  intro r
  let W := csmW n S b L
  let v := ∑ q ∈ W, branchCost q
  let t := 5+11+(if b then 6 else 0)
  let U := kdnU n S b
  let A := U*(1+1/2^500)
  have sub : csmW n S b L ⊆ kdnOutside n S b := by rw [lvd_split]; exact sdiff_subset
  have upper := (kdn_interval D large ha hb sub).2
  rw [lvd_rest sel (by decide) b] at upper
  have nn : 0 ≤ a := zero_le_one.trans rate
  have rn : 0 ≤ r := by unfold r csmRatio; positivity
  have cn : 0 ≤ cinPair b := by cases b <;> norm_num [cinPair]
  have wn : 0 ≤ arnRatio W := prod_nonneg fun _ _ => by positivity
  have weight : hthTail 11 23 * z ≤ a^v * A := calc
    _ ≤ hthTail 11 23 * (a^v * arnRatio W) :=
      mul_le_mul_of_nonneg_left bound (hth_nonneg (by decide))
    _ ≤ arnRatio L * (a^v * arnRatio W) :=
      mul_le_mul_of_nonneg_right far (mul_nonneg (pow_nonneg nn _) wn)
    _ = a^v * (arnRatio W * arnRatio L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (pow_nonneg nn _)
  have mp : 0 < aubOdd S (sourceForest n S 2) :=
    lt_of_lt_of_le (by positivity) (crs_limits D _).1
  have cmp : cinPair b * r * A ≤ csmU b := lvd_compare mp _ b
  have room : v+t ≤ kdnM n S := lvd_budget D hb sel (by decide)
  have un : 0 ≤ csmU b := by unfold csmU; positivity
  have reserve : (if b then 22 else 16) = t := by unfold t; cases b <;> decide
  rw [reserve]
  calc
    _ = (a^t * (cinPair b * r)) * (hthTail 11 23 * z) := by ring
    _ ≤ (a^t * (cinPair b * r)) * (a^v * A) :=
      mul_le_mul_of_nonneg_left weight (mul_nonneg (pow_nonneg nn _) (mul_nonneg cn rn))
    _ = a^(v+t) * (cinPair b * r * A) := by rw [pow_add]; ring
    _ ≤ a^(v+t) * csmU b := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate room) un

theorem sdq_outside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 14)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let r := csmRatio (kdnM n S) (aubOdd S (sourceForest n S 2))
    lrwRate^(if b then 22 else 16) *
      (hthTail 11 23 * cinPair b * (r * ∏ q ∈ lrwSet b \ lotChosen n S, lrwW q)) ≤
      lrwRate^(kdnM n S) * csmU b := by
  intro r
  obtain ⟨L,sel,far⟩ := sdq_select D large shape cost
  have hb := kdn_branch D large shape (cost.trans (by decide : 14 ≤ 22)) ha
  have closed := lvd_top D ha hb sel.1
  have sub : csmW n S b L ⊆ kdnOutside n S b := by rw [lvd_split]; exact sdiff_subset
  have dis : Disjoint (lvdSkip b ∪ lotChosen n S) (csmW n S b L) := by
    apply disjoint_left.mpr
    intro q qm wm
    rcases mem_union.mp qm with sk|fm
    · exact disjoint_left.mp (lvd_skip D large ha hb) sk (mem_union.mpr (Or.inr (sub wm)))
    exact disjoint_left.mp (lvd_disjoint n S b) (lot_inside n S fm) (sub wm)
  apply sdq_price D large ha hb sel far lrw_rate
  exact (lvd_delete (K := lrwD) (w := lrwW) dis
    (fun q _ => ⟨(lrw_unit q).1.le,(lrw_unit q).2⟩)).trans (lrw_filter D shape closed)

#print axioms sdq_cap
#print axioms sdq_ranks
#print axioms sdq_select
#print axioms sdq_price
#print axioms sdq_outside

end FiveSeedForest
