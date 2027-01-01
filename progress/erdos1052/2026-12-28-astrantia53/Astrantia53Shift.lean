import Astilbe53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

/-- Ordinary children are disjoint from the roots at both thresholds. -/
theorem asr_counts (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S) :
    let T := (kdnOutside n S false).filter fun r => r ∣ q+1
    T.card + (acnPairs n S).card ≤ 55 ∧
      (T.filter fun r => 2^24 ≤ r).card + (acnPairs n S).card ≤ 22 := by
  intro T
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have total : (kdnOutside n S false).card ≤ 55 := by
    have paid := kdn_budget D hb (X := ∅) (empty_subset _)
    simp [at60] at paid
    omega
  have roots : (acnPairs n S).card ≤ (adoRoots n S).card := acn_count D large shape
  have m := (mem_sdiff.mp (ado_root_mem D large cost at60 qm).1).1
  have dis : Disjoint T (adoRoots n S) :=
    disjoint_left.mpr fun _ rm root => ado_no_child D m root (mem_filter.mp rm).2
  have both : T ∪ adoRoots n S ⊆ kdnOutside n S false := by
    intro r rm
    rcases mem_union.mp rm with child | root
    · exact (mem_filter.mp child).1
    exact (mem_sdiff.mp (ado_root_mem D large cost at60 root).1).1
  have all := (card_le_card both).trans total
  rw [card_union_of_disjoint dis] at all
  have top : (T.filter fun r => 2^24 ≤ r) ∪ adoRoots n S ⊆
      (crdOutside n S \ S).filter fun r => 2^24 ≤ r := by
    intro r rm
    rcases mem_union.mp rm with child | root
    · obtain ⟨mem,lo⟩ := mem_filter.mp child
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp mem).1).1,lo⟩
    exact mem_filter.mpr ⟨(mem_filter.mp root).1,(ado_root_mem D large cost at60 root).2.le⟩
  have big := (card_le_card top).trans (abl_large D large cost at60)
  rw [card_union_of_disjoint (dis.mono_left (filter_subset _ _))] at big
  omega

#print axioms asr_counts

/-- Count a child below the cutoff with 24 bits, a child in the upper
tier with 107 bits. Each reserved root removes one place from both
budgets, saving exactly 107 bits. -/
theorem asr_width (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S)
    (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    q+1 ≤ 2^(3291 - 107*(acnPairs n S).card) := by
  let T := (kdnOutside n S false).filter fun r => r ∣ q+1
  let P := fun r : ℕ => 2^24 ≤ r
  obtain ⟨total,high⟩ := asr_counts D large cost at60 qm
  have above : (∏ r ∈ T.filter P, r) ≤ (2^107)^(T.filter P).card := by
    calc
      _ ≤ ∏ _r ∈ T.filter P, 2^107 := by
        apply prod_le_prod'
        intro r rm
        obtain ⟨mem,lo⟩ := mem_filter.mp rm
        obtain ⟨out,dv⟩ := mem_filter.mp mem
        exact le_of_not_gt fun gt => miss r (mem_filter.mpr ⟨out,gt.le⟩) dv
      _ = (2^107)^(T.filter P).card := prod_const _
  have below : (∏ r ∈ T.filter (fun r => ¬P r), r) ≤ (2^24)^(T.filter (fun r => ¬P r)).card := by
    calc
      _ ≤ ∏ _r ∈ T.filter (fun r => ¬P r), 2^24 := by
        apply prod_le_prod'
        intro r rm
        exact (lt_of_not_ge (mem_filter.mp rm).2).le
      _ = (2^24)^(T.filter (fun r => ¬P r)).card := prod_const _
  change T.card + (acnPairs n S).card ≤ 55 at total
  change (T.filter P).card + (acnPairs n S).card ≤ 22 at high
  have split := card_filter_add_card_filter_not (s := T) P
  have bits : 145 + (107*(T.filter P).card + 24*(T.filter (fun r => ¬P r)).card) ≤
      3291 - 107*(acnPairs n S).card := by omega
  apply (ant_split D large cost at60 qm labels).trans
  change 2*(2^24)^6 * (∏ r ∈ T, r) ≤ _
  rw [←prod_filter_mul_prod_filter_not T P]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul above below)).trans ?_
  rw [show 2*(2^24)^6 = (2:ℕ)^145 by decide, ←pow_mul (2:ℕ) 107, ←pow_mul (2:ℕ) 24, ←pow_add, ←pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two bits

#print axioms asr_width

theorem asr_shift (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 12 ≤ (acnPairs n S).card) (qm : q ∈ adoRoots n S)
    (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    q+1 ≤ 2^2007 :=
  (asr_width D large cost at60 qm labels miss).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

#print axioms asr_shift

end FiveSeedForest
