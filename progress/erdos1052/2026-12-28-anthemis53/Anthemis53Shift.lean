import Angelica53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S C : Finset ℕ}

/-- Each ordinary child appears once. Split the remaining factors
between the single factor of two and the five repeated primes. -/
theorem ant_split (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S) (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) :
    q+1 ≤ (2 * (2^24)^6) * ∏ r ∈ (kdnOutside n S false).filter (fun r => r ∣ q+1), r := by
  let X := q+1
  let T := (kdnOutside n S false).filter fun r => r ∣ X
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have m := (mem_sdiff.mp (ado_root_mem D large cost at60 qm).1).1
  have cover : X.primeFactors ⊆ insert 2 S ∪ T := by
    intro r rm
    by_cases base : r ∈ insert 2 S
    · exact mem_union_left _ base
    obtain ⟨ne,away⟩ := not_or.mp (fun h => base (mem_insert.mpr h))
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp rm
    exact mem_union_right _ (mem_filter.mpr ⟨(lvd_child D ha hb m pr ne away dv).1,dv⟩)
  have dis : Disjoint (insert 2 S) T := by
    apply disjoint_left.mpr
    intro r base rm
    have outside := (mem_filter.mp rm).1
    obtain ⟨_,ne,away⟩ := mem_filter.mp (mem_of_mem_erase (lvd_sub D false outside))
    exact (mem_insert.mp base).elim ne away
  have fact (r e : ℕ) (pr : r.Prime) (miss : ¬r^(e+1) ∣ X) : X.factorization r ≤ e := by
    by_contra! high
    exact miss ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr high)
  have two : X.factorization 2 ≤ 1 := by
    have step := (yrr_root D large shape (((trx_complete D large cost).2 at60).1)
      (mem_filter.mp qm).1 (mem_filter.mp qm).2).1
    have lo := (ado_root_mem D large cost at60 qm).2
    exact fact 2 1 Nat.prime_two (show ¬4 ∣ q+1 by omega)
  have bases : (∏ r ∈ S, r^X.factorization r) ≤ (2^24)^6 := by
    calc
      _ ≤ ∏ r ∈ S, r^6 := by
        apply prod_le_prod'
        intro r rm
        have pr := ((D.repeated r).mp rm).1
        exact Nat.pow_le_pow_right pr.pos (fact r 6 pr (labels r rm))
      _ = (∏ r ∈ S, r)^6 := prod_pow _ _ _
      _ ≤ (2^24)^6 := Nat.pow_le_pow_left (by rw [shape]; decide) _
  have rest : (∏ r ∈ T, r^X.factorization r) ≤ ∏ r ∈ T, r := by
    apply prod_le_prod'
    intro r rm
    have outside := (mem_filter.mp rm).1
    obtain ⟨po,away⟩ := mem_sdiff.mp (mem_sdiff.mp outside).1
    have pr := (crl_plain D po away).2.1
    exact (Nat.pow_le_pow_right pr.pos (fact r 1 pr (lvd_once D ha hb m outside))).trans
      (pow_one r).le
  calc
    X = ∏ r ∈ X.primeFactors, r^X.factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    _ = ∏ r ∈ insert 2 S ∪ T, r^X.factorization r := by
      apply prod_subset cover
      intro r _ miss
      have zero : X.factorization r = 0 := by
        by_contra ne
        exact miss (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using ne)
      rw [zero,pow_zero]
    _ ≤ _ := by
      rw [prod_union dis, prod_insert (by rw [shape]; decide : 2 ∉ S)]
      have small := (Nat.pow_le_pow_right Nat.zero_lt_two two).trans (pow_one 2).le
      exact Nat.mul_le_mul (Nat.mul_le_mul small bases) rest

#print axioms ant_split

/-- Count all children, and separately the children above the first
threshold. Roots already occupy at least fourteen places in both sets. -/
theorem ant_counts (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) (qm : q ∈ adoRoots n S) :
    let T := (kdnOutside n S false).filter fun r => r ∣ q+1
    T.card ≤ 41 ∧ (T.filter fun r => 2^24 ≤ r).card ≤ 8 := by
  intro T
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have total : (kdnOutside n S false).card ≤ 55 := by
    have paid := kdn_budget D hb (X := ∅) (empty_subset _)
    simp [at60] at paid
    omega
  have roots : 14 ≤ (adoRoots n S).card := many.trans (acn_count D large shape)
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

#print axioms ant_counts

theorem ant_shift (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) (qm : q ∈ adoRoots n S)
    (labels : ∀ p ∈ S, ¬p^7 ∣ q+1) (miss : ∀ r ∈ angHigh n S, ¬r ∣ q+1) :
    q+1 ≤ 2^1985 := by
  let T := (kdnOutside n S false).filter fun r => r ∣ q+1
  let P := fun r : ℕ => 2^24 ≤ r
  obtain ⟨total,high⟩ := ant_counts D large cost at60 many qm
  have above : (∏ r ∈ T.filter P, r) ≤ (2^107)^8 := by
    calc
      _ ≤ ∏ _r ∈ T.filter P, 2^107 := by
        apply prod_le_prod'
        intro r rm
        obtain ⟨mem,lo⟩ := mem_filter.mp rm
        obtain ⟨out,dv⟩ := mem_filter.mp mem
        exact le_of_not_gt fun gt => miss r (mem_filter.mpr ⟨out,gt.le⟩) dv
      _ = (2^107)^(T.filter P).card := prod_const _
      _ ≤ (2^107)^8 := Nat.pow_le_pow_right (by positivity) high
  have below : (∏ r ∈ T.filter (fun r => ¬P r), r) ≤ (2^24)^41 := by
    calc
      _ ≤ ∏ _r ∈ T.filter (fun r => ¬P r), 2^24 := by
        apply prod_le_prod'
        intro r rm
        exact (lt_of_not_ge (mem_filter.mp rm).2).le
      _ = (2^24)^(T.filter (fun r => ¬P r)).card := prod_const _
      _ ≤ (2^24)^41 := Nat.pow_le_pow_right (by positivity)
        ((card_filter_le _ _).trans total)
  apply (ant_split D large cost at60 qm labels).trans
  change 2*(2^24)^6 * (∏ r ∈ T, r) ≤ _
  rw [←prod_filter_mul_prod_filter_not T P]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul above below)).trans (by decide +kernel)

#print axioms ant_shift

end FiveSeedForest
