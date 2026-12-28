import Nerine53Suffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {b : Bool} {h : ChvVector} {L e p m j n : ℕ} {S O Y F : Finset ℕ}
    {A : List ℕ} {r : ℚ}

/-- State of the continuation after all small candidates have been
processed. Here j counts every remaining slot, including the reserve. -/
def nerTail (b : Bool) (m : ℕ) (O Y : Finset ℕ) (L j : ℕ) (r : ℚ) (F : Finset ℕ) : Prop :=
  Y ⊆ O ∧ r = arnRatio Y ∧ nerFree O Y F ∧
    (∑ q ∈ Y, branchCost q) + (if b then 6 else 0) + 5 + j = m ∧
    ∀ q ∈ O \ Y, L ≤ q

theorem ner_tail (ok : nerPossible b h L O A [] e r F) :
    nerTail b (fmtBits h) O (nrxPrefix O L) L (e+11) r F :=
  ⟨filter_subset _ _, ner_leaf ok⟩

def nerAfter (p : ℕ) (F : Finset ℕ) := insert p (F \ F.filter (fun q => q ∣ p+1))

theorem ner_next (sep : nerSep O) (tail : nerTail b m O Y L j r F)
    (pm : p ∈ O \ Y) (least : ∀ q ∈ O \ Y, p ≤ q) (fit : branchCost p ≤ j) :
    nerTail b m O (insert p Y) (p+1) (j-branchCost p) (r * nrxPart p) (nerAfter p F) := by
  obtain ⟨sub, ratio, free, spent, _⟩ := tail
  obtain ⟨member, miss⟩ := mem_sdiff.mp pm
  refine ⟨insert_subset member sub, ?_, ?_, ?_, ?_⟩
  · rw [ratio, nrxPart, arnRatio, arnRatio, prod_insert miss, mul_comm]
  · exact ner_free_step (B := F.filter (fun q => q ∣ p+1)) sep sub free member
      (fun _ hm => (mem_filter.mp hm).2)
  · rw [sum_insert miss]
    omega
  intro q qm
  obtain ⟨qo, notin⟩ := mem_sdiff.mp qm
  have old : q ∈ O \ Y := mem_sdiff.mpr ⟨qo, fun x => notin (mem_insert_of_mem x)⟩
  have ne : q ≠ p := fun eq => notin (mem_insert.mpr (Or.inl eq))
  exact lt_of_le_of_ne (least q old) ne.symm

theorem ner_base (b : Bool) : ∀ z ∈ mmxGroups b, (if b then 22 else 16) ≤ fmtBits z.1 := by
  cases b <;> decide +kernel

/-- All verified filtered tables have a feasible initial state with the
same fixed compatible mask. The remaining obligations are the numerical
prefix and interval certificates. -/
theorem ner_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    let O := kdnOutside n S b
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, Disjoint A.toFinset O ∧
      ∀ L ≤ 58000, ∀ R, myxFilter b M R →
        nerPossible b h L O A (nrxRows L R) (nrxSlots b (fmtBits h)) 1 ∅ := by
  intro h O
  obtain ⟨M, hit, ⟨A, pick, dis⟩, all⟩ := nrx_complete D large shape cost ha
  refine ⟨M, hit, A, pick, dis, ?_⟩
  intro L small R test
  obtain ⟨tests, applyFilter⟩ := all L small
  obtain ⟨cover, sorted⟩ := applyFilter R test
  have sep : nerSep O := fun _ pm _ sm _ qm => lvd_unique D pm sm qm
  exact ner_start ⟨sep, dis, tests, ner_base b (h,M) hit, nrx_bits b (h,M) hit⟩ cover sorted

#print axioms ner_tail
#print axioms ner_next
#print axioms ner_base
#print axioms ner_complete

end FiveSeedForest
