import Bluebell53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

/-- If no high prime divides the shift, every member of the union
uses one place in each ordinary-prime budget. -/
theorem bst_counts (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    let T := (kdnOutside n S false).filter fun r => r ∣ q+1
    let U := angHigh n S ∪ adoRoots n S
    T.card + U.card ≤ 55 ∧
      (T.filter fun r => 2^24 ≤ r).card + U.card ≤ 22 ∧
      (T.filter fun r => 2^27 ≤ r).card + U.card ≤ 21 := by
  intro T U
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have total : (kdnOutside n S false).card ≤ 55 := by
    have paid := kdn_budget D hb (X := ∅) (empty_subset _)
    simp [at60] at paid
    omega
  have parent := (mem_sdiff.mp (ado_root_mem D large cost at60 qm).1).1
  have dis : Disjoint T U := by
    apply disjoint_left.mpr
    intro r rm um
    have dv := (mem_filter.mp rm).2
    rcases mem_union.mp um with high | root
    · exact miss r high dv
    exact ado_no_child D parent root dv
  have above : U ⊆ (kdnOutside n S false).filter (fun r => 2^27 ≤ r) :=
    blb_above D large cost at60
  have allSub : T ∪ U ⊆ kdnOutside n S false :=
    union_subset (filter_subset _ _) (above.trans (filter_subset _ _))
  have all := (card_le_card allSub).trans total
  have sub (cut : ℕ) (low : cut ≤ 2^27) :
      (T.filter fun r => cut ≤ r) ∪ U ⊆
        (kdnOutside n S false).filter (fun r => cut ≤ r) := by
    intro r rm
    rcases mem_union.mp rm with child | reserved
    · obtain ⟨mem,hi⟩ := mem_filter.mp child
      exact mem_filter.mpr ⟨(mem_filter.mp mem).1,hi⟩
    obtain ⟨out,hi⟩ := mem_filter.mp (above reserved)
    exact mem_filter.mpr ⟨out,low.trans hi⟩
  have cap24 : ((kdnOutside n S false).filter fun r => 2^24 ≤ r).card ≤ 22 := by
    rw [ado_outside]
    exact abl_large D large cost at60
  have middle := (card_le_card (sub (2^24) (by decide))).trans cap24
  have top := (card_le_card (sub (2^27) le_rfl)).trans (asr_large D large cost at60)
  rw [card_union_of_disjoint dis] at all
  rw [card_union_of_disjoint (dis.mono_left (filter_subset _ _))] at middle
  rw [card_union_of_disjoint (dis.mono_left (filter_subset _ _))] at top
  exact ⟨all,middle,top⟩

#print axioms bst_counts

/-- The three tiers charge 24, 27 and 107 bits per child.
The union uses at least eleven places in each of the three budgets. -/
theorem bst_shift (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 9 ≤ (acnPairs n S).card) (qm : q ∈ adoRoots n S)
    (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    q+1 ≤ 2^2034 := by
  let T := (kdnOutside n S false).filter fun r => r ∣ q+1
  let P := fun r : ℕ => 2^24 ≤ r
  let Q := fun r : ℕ => 2^27 ≤ r
  let U := angHigh n S ∪ adoRoots n S
  have reserve : 11 ≤ U.card := by
    have paid := ang_double D large cost at60
    have left : (angHigh n S).card ≤ U.card := card_le_card subset_union_left
    have right : (adoRoots n S).card ≤ U.card := card_le_card subset_union_right
    omega
  obtain ⟨total,high,top⟩ := bst_counts D large cost at60 qm miss
  have nested : (T.filter P).filter Q = T.filter Q := by
    ext r
    simp only [mem_filter]
    exact ⟨fun ⟨⟨mem,_⟩,hi⟩ => ⟨mem,hi⟩,
      fun ⟨mem,hi⟩ => ⟨⟨mem,(by decide : (2:ℕ)^24 ≤ 2^27).trans hi⟩,hi⟩⟩
  have upper : (∏ r ∈ (T.filter P).filter Q, r) ≤ (2^107)^((T.filter P).filter Q).card := by
    calc
      _ ≤ ∏ _r ∈ (T.filter P).filter Q, 2^107 := by
        apply prod_le_prod'
        intro r rm
        have mem := (mem_filter.mp (mem_filter.mp rm).1).1
        obtain ⟨out,dv⟩ := mem_filter.mp mem
        exact le_of_not_gt fun gt => miss r (mem_filter.mpr ⟨out,gt.le⟩) dv
      _ = (2^107)^((T.filter P).filter Q).card := prod_const _
  have middle : (∏ r ∈ (T.filter P).filter (fun r => ¬Q r), r) ≤
      (2^27)^((T.filter P).filter (fun r => ¬Q r)).card := by
    calc
      _ ≤ ∏ _r ∈ (T.filter P).filter (fun r => ¬Q r), 2^27 := by
        apply prod_le_prod'
        intro r rm
        exact (lt_of_not_ge (mem_filter.mp rm).2).le
      _ = _ := prod_const _
  have lower : (∏ r ∈ T.filter (fun r => ¬P r), r) ≤
      (2^24)^(T.filter (fun r => ¬P r)).card := by
    calc
      _ ≤ ∏ _r ∈ T.filter (fun r => ¬P r), 2^24 := by
        apply prod_le_prod'
        intro r rm
        exact (lt_of_not_ge (mem_filter.mp rm).2).le
      _ = _ := prod_const _
  change T.card + U.card ≤ 55 at total
  change (T.filter P).card + U.card ≤ 22 at high
  change (T.filter Q).card + U.card ≤ 21 at top
  rw [←nested] at top
  have split24 := card_filter_add_card_filter_not (s := T) P
  have split27 := card_filter_add_card_filter_not (s := T.filter P) Q
  have bits : 145 + ((107*((T.filter P).filter Q).card +
      27*((T.filter P).filter (fun r => ¬Q r)).card) +
      24*(T.filter (fun r => ¬P r)).card) ≤ 2034 := by omega
  apply (ant_split D large cost at60 qm labels).trans
  change 2*(2^24)^6 * (∏ r ∈ T, r) ≤ _
  rw [←prod_filter_mul_prod_filter_not T P, ←prod_filter_mul_prod_filter_not (T.filter P) Q]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul upper middle) lower)).trans ?_
  rw [show 2*(2^24)^6 = (2:ℕ)^145 by decide, ←pow_mul (2:ℕ) 107,
    ←pow_mul (2:ℕ) 27, ←pow_mul (2:ℕ) 24, ←pow_add, ←pow_add, ←pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two bits

#print axioms bst_shift

end FiveSeedForest
