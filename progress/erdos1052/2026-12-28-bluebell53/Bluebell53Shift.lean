import Bellflower53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

/-- The roots occupy part of the budget of 21 at the second threshold. -/
theorem blb_top (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S) :
    let T := (kdnOutside n S false).filter fun r => r ∣ q+1
    (T.filter fun r => 2^27 ≤ r).card + (acnPairs n S).card ≤ 21 := by
  intro T
  have shape := (scl_equality D large cost).1
  have roots : (acnPairs n S).card ≤ (adoRoots n S).card := acn_count D large shape
  have m := (mem_sdiff.mp (ado_root_mem D large cost at60 qm).1).1
  have dis : Disjoint (T.filter fun r => 2^27 ≤ r) (adoRoots n S) :=
    disjoint_left.mpr fun _ rm root =>
      ado_no_child D m root (mem_filter.mp (mem_filter.mp rm).1).2
  have sub : (T.filter fun r => 2^27 ≤ r) ∪ adoRoots n S ⊆
      (kdnOutside n S false).filter fun r => 2^27 ≤ r := by
    intro r rm
    rcases mem_union.mp rm with child | root
    · obtain ⟨mem,lo⟩ := mem_filter.mp child
      exact mem_filter.mpr ⟨(mem_filter.mp mem).1,lo⟩
    obtain ⟨out,hit⟩ := mem_filter.mp root
    exact mem_filter.mpr ⟨(mem_sdiff.mp (ado_root_mem D large cost at60 root).1).1,
      (aml_complete D large cost at60 out hit).le⟩
  have paid := (card_le_card sub).trans (asr_large D large cost at60)
  rw [card_union_of_disjoint dis] at paid
  omega

#print axioms blb_top

/-- The three tiers charge 24, 27 and 107 bits per child. Each root
uses one place at all three thresholds. -/
theorem blb_shift (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 11 ≤ (acnPairs n S).card) (qm : q ∈ adoRoots n S)
    (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    q+1 ≤ 2^2034 := by
  let T := (kdnOutside n S false).filter fun r => r ∣ q+1
  let P := fun r : ℕ => 2^24 ≤ r
  let Q := fun r : ℕ => 2^27 ≤ r
  obtain ⟨total,high⟩ := asr_counts D large cost at60 qm
  have top := blb_top D large cost at60 qm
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
  change T.card + (acnPairs n S).card ≤ 55 at total
  change (T.filter P).card + (acnPairs n S).card ≤ 22 at high
  change (T.filter Q).card + (acnPairs n S).card ≤ 21 at top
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

#print axioms blb_shift

end FiveSeedForest
