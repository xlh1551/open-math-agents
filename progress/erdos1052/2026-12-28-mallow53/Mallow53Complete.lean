import Mallow53Binary

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem mlw_index (D : Data n S) (shape : S = crlLabels 53) :
    let T := sourceForest n S 2
    let v := chvVector T 53
    let M := aubOdd S T
    chvProduct 53 v = M ∧ fmtBits v = kdnM n S ∧
      fmtRatio v = csmRatio (kdnM n S) M := by
  intro T v M
  have prod : chvProduct 53 v = M := by
    unfold v M
    rw [fmt_product, shape]
  have bits : fmtBits v = kdnM n S := by
    rw [fmtBits, prod]
    exact (chv_index D).symm
  exact ⟨prod, bits, by rw [fmtRatio, bits, prod]⟩

/-- At cost twelve the numerical prices and charge constraints hold for
the actual free and paid selections. Their union remains excluded from
the entire outside forest, including primes reserved for the price bound. -/
theorem mlw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let v := chvVector (sourceForest n S 2) 53
    ∃ G E : Finset ℕ, mlwValid b v G E ∧ G ∪ E = lotChosen n S ∧
      Disjoint (G ∪ E) (kdnOutside n S b) := by
  intro v
  let T := sourceForest n S 2
  let X := lotChosen n S
  let G := X ∩ lotFreeOf b
  let E := X ∩ (lotPaidOf b).toFinset
  obtain ⟨prod, bits, rate⟩ := mlw_index D shape
  obtain ⟨sub, sep, budget, eleven, out, bin⟩ := lot_complete D large shape cost.le ha
  obtain ⟨dis, join⟩ := lot_parts sub
  have split : X = G ∪ E := by rw [union_comm]; exact join.symm
  have free : G ⊆ lotFreeOf b := inter_subset_right
  have pay (s : ℕ) (sm : s ∈ crlLabels 53) : charge X s = charge E s :=
    mlw_paid free split dis.symm sm
  refine ⟨G, E, ?_, split.symm, by rw [←split]; exact sep⟩
  refine ⟨free, inter_subset_right, ?_, ?_, ?_, ?_, mlw_outside sub split dis.symm ?_,
    mlw_binary free split dis.symm budget ?_⟩
  · rw [fmt_count, ←shape]
    exact cost
  · rw [bits, prod]
    exact chv_lower D
  · intro s sm
    rw [fmt_get T sm, ←pay s sm]
    exact budget s
  · intro on
    rw [←pay 11 (by decide)]
    exact eleven on
  · rw [rate, bits]
    exact out
  rw [rate]
  exact bin

/-- Any family of recorded subsets covering the numerical selections
gives a recorded set disjoint from the outside. Only inclusion of the
recorded set in the selection is needed. -/
theorem mlw_transfer (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2)
    (rows : ChvVector → List (List ℕ))
    (cover : ∀ v G E, mlwValid b v G E → ∃ A ∈ rows v, A.toFinset ⊆ G ∪ E) :
    let v := chvVector (sourceForest n S 2) 53
    ∃ A ∈ rows v, Disjoint A.toFinset (kdnOutside n S b) := by
  intro v
  obtain ⟨G, E, ok, _, sep⟩ := mlw_complete D large shape cost ha
  obtain ⟨A, hit, sub⟩ := cover v G E ok
  exact ⟨A, hit, disjoint_left.mpr fun _ h => disjoint_left.mp sep (sub h)⟩

#print axioms mlw_index
#print axioms mlw_complete
#print axioms mlw_transfer

end FiveSeedForest
