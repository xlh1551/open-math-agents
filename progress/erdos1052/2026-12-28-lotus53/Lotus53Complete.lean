import Lotus53Tail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S F : Finset ℕ} {b : Bool}

theorem lot_inside (n : ℕ) (S : Finset ℕ) :
    lotChosen n S ⊆ anchorForest n S :=
  inter_subset_left.trans (filter_subset _ _)

theorem lot_avail (skip : Disjoint (lvdSkip b) (anchorForest n S ∪ kdnOutside n S b)) :
    lotChosen n S ⊆ lotAvail b := by
  intro q h
  exact mem_sdiff.mpr ⟨(mem_inter.mp h).2, fun hit =>
    disjoint_left.mp skip hit (mem_union.mpr (Or.inl (lot_inside n S h)))⟩

/-- Split an admissible terminal selection into the ordered paid list
and the free keys, keeping their union equal to the given selection. -/
theorem lot_parts (sub : F ⊆ lotAvail b) :
    let E := F ∩ (lotPaidOf b).toFinset
    let G := F ∩ lotFreeOf b
    Disjoint E G ∧ E ∪ G = F := by
  intro E G
  have dis := (lot_size b).2.2.1
  rw [lot_split] at sub
  refine ⟨disjoint_left.mpr fun _ h k =>
    disjoint_left.mp dis (mem_inter.mp h).2 (mem_inter.mp k).2, ?_⟩
  apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
  intro q qm
  rcases mem_union.mp (sub qm) with p|g
  · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨qm, p⟩))
  exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨qm, g⟩))

theorem lot_binary (D : Data n S) (shape : S = crlLabels 53)
    (bound : arnRatio (anchorForest n S) ≤
      csmRatio (kdnM n S) (aubOdd S (sourceForest n S 2)) * (1+1/2^30)) :
    let T := sourceForest n S 2
    let r := csmRatio (kdnM n S) (aubOdd S T)
    let F := lotChosen n S
    lotTail * (∏ q ∈ F, llbY q) ≤
      (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge F s)) * (r * (1+1/2^30)) := by
  intro T r F
  have sel : F ⊆ arn_terminals (anchorForest n S) := inter_subset_left
  have sub : anchorForest n S ⊆ T := fun _ h => mem_of_mem_erase h
  have nn : 0 ≤ ∏ q ∈ F, llbY q := prod_nonneg fun _ h =>
    (llb_y_pos (ced_spec D ((chr_anchor n S).1 (lot_inside n S h))).1.one_lt).le
  rw [mul_comm lotTail]
  apply le_trans (mul_le_mul_of_nonneg_left (lot_tail D shape) nn)
  apply (llp_complete D shape (chr_anchor n S) sub sel).trans
  exact mul_le_mul_of_nonneg_left bound
    (prod_nonneg fun s _ => pow_nonneg (zero_le_one.trans (llp_rate s)) _)

/-- The actual terminal selection satisfies both primary inequalities,
the budget on each label and exact exhaustion at 11 in the low branch.
All selected keys stay forbidden in the full outside forest. -/
theorem lot_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let T := sourceForest n S 2
    let m := kdnM n S
    let r := csmRatio m (aubOdd S T)
    let F := lotChosen n S
    F ⊆ lotAvail b ∧ Disjoint F (kdnOutside n S b) ∧
    (∀ s : ℕ, charge F s ≤ charge T s) ∧
    (b = true → charge F 11 = charge T 11) ∧
    lrwRate^(if b then 22 else 16) *
        (hthTail 11 23 * cinPair b * (r * ∏ q ∈ lrwSet b \ F, lrwW q)) ≤
      lrwRate^m * csmU b ∧
    lotTail * (∏ q ∈ F, llbY q) ≤
      (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge F s)) * (r * (1+1/2^30)) := by
  intro T m r F
  obtain ⟨sep, skip, pay, eq, bound, price⟩ :=
    lrw_complete D large shape cost ha lot_keys
  exact ⟨lot_avail skip, sep, pay, eq, price, lot_binary D shape bound⟩

#print axioms lot_inside
#print axioms lot_avail
#print axioms lot_parts
#print axioms lot_binary
#print axioms lot_complete

end FiveSeedForest
