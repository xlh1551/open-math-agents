import Adonis53Support

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n j p : ℕ} {S F : Finset ℕ} {r : ℚ}

theorem ado_partition (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    crdOutside n S \ adoPrefix n S = S ∪ adoRest n S ∧
      Disjoint S (adoRest n S) ∧ S.card = 5 := by
  have prefixSub : adoPrefix n S ⊆ crdOutside n S \ S := by
    rw [← ado_outside]
    exact filter_subset _ _
  have rest : adoRest n S ⊆ crdOutside n S \ S := by
    rw [← ado_outside]
    exact sdiff_subset
  refine ⟨?_, disjoint_left.mpr (fun _ sm rm => (mem_sdiff.mp (rest rm)).2 sm), ?_⟩
  · ext q
    constructor
    · intro qm
      obtain ⟨outside, fresh⟩ := mem_sdiff.mp qm
      by_cases sm : q ∈ S
      · exact mem_union.mpr (Or.inl sm)
      have plain : q ∈ kdnOutside n S false := by
        rw [ado_outside]
        exact mem_sdiff.mpr ⟨outside, sm⟩
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨plain, fresh⟩))
    · intro qm
      rcases mem_union.mp qm with sm | rm
      · exact mem_sdiff.mpr ⟨crd_cover D sm, fun h => (mem_sdiff.mp (prefixSub h)).2 sm⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (rest rm)).1, (mem_sdiff.mp rm).2⟩
  · rw [(scl_equality D large cost).1]
    decide

theorem ado_budget (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tail : nerTail false 60 (kdnOutside n S false) (adoPrefix n S) 58000 j r F) :
    (adoRest n S).card ≤ j ∧ j ≤ 55 := by
  have four := ((trx_complete D large cost).2 at60).1
  have hb : false = true ↔ ¬4 ∣ n.factorization 11 := by simp [four]
  have paid := kdn_budget D hb tail.1
  have spent := tail.2.2.2.1
  change (∑ q ∈ adoPrefix n S, branchCost q) + (5 + (adoRest n S).card) ≤ kdnM n S at paid
  change (∑ q ∈ adoPrefix n S, branchCost q) + 5 + j = 60 at spent
  omega

theorem ado_odd (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tail : nerTail false 60 (kdnOutside n S false) (adoPrefix n S) 58000 22 r F)
    (num : (adoRoots n S).card = 21) (pm : p ∈ adoRest n S) (out : p ∉ adoRoots n S) :
    ∃ b, p+1 = 2*b ∧ ¬2 ∣ b := by
  have four := ((trx_complete D large cost).2 at60).1
  have hb : false = true ↔ ¬4 ∣ n.factorization 11 := by simp [four]
  obtain ⟨inside, fresh⟩ := mem_sdiff.mp pm
  have avail : adoRoots n S ⊆ kdnOutside n S false \ insert p (adoPrefix n S) := by
    intro q qm
    obtain ⟨member, miss⟩ := mem_sdiff.mp (ado_root_mem D large cost at60 qm).1
    exact mem_sdiff.mpr ⟨member, fun h =>
      (mem_insert.mp h).elim (fun e => out (e ▸ qm)) miss⟩
  have low := card_le_card avail
  have paid := kdn_budget D hb (insert_subset inside tail.1)
  have spent := tail.2.2.2.1
  change (∑ q ∈ insert p (adoPrefix n S), branchCost q) +
    (5 + (kdnOutside n S false \ insert p (adoPrefix n S)).card) ≤ kdnM n S at paid
  change (∑ q ∈ adoPrefix n S, branchCost q) + 5 + 22 = 60 at spent
  rw [sum_insert fresh] at paid
  have bound : branchCost p ≤ 1 := by omega
  have plain : p ∈ crdOutside n S \ S := by rwa [← ado_outside]
  obtain ⟨member, away⟩ := mem_sdiff.mp plain
  have residue := (crl_plain D member away).2.2
  have two : 2 ∣ p+1 := by omega
  obtain ⟨b, eq⟩ := two
  refine ⟨b, eq, ?_⟩
  intro even
  have twice : 2^2 ∣ p+1 := by
    rw [eq, show (2 : ℕ)^2 = 2*2 by decide]
    exact Nat.mul_dvd_mul_left 2 even
  have value := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp twice
  exact (show ¬2 ≤ branchCost p by omega) value

#print axioms ado_partition
#print axioms ado_budget
#print axioms ado_odd

end FiveSeedForest
