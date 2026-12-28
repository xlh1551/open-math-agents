import Nerine53State

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {b : Bool} {h : ChvVector} {L p c e : ℕ} {O X Y F : Finset ℕ}
    {A C : List ℕ} {R : List MyxRow} {r : ℚ}

theorem ner_start (ctx : NerContext b h L O A)
    (cover : myxCover (nrxPrefix O L) R) (sorted : R.Pairwise (fun x y => x.1 < y.1)) :
    nerPossible b h L O A R (nrxSlots b (fmtBits h)) 1 ∅ :=
  ⟨ctx, sorted, nrxPrefix O L, ∅, empty_union _, by simp, cover,
    by simp [nerFree], by simp, by simp [arnRatio]⟩

theorem ner_budget (ctx : NerContext b h L O A)
    (used : Y ∪ X = nrxPrefix O L) (dis : Disjoint Y X)
    (spent : (∑ q ∈ Y, branchCost q) + e = nrxSlots b (fmtBits h)) :
    (∑ q ∈ X, branchCost q) ≤ e ∧ e ≤ 50 := by
  have cap := ctx.tests.1
  rw [←used, sum_union dis] at cap
  have bound := ctx.cap
  have size : nrxSlots b (fmtBits h) ≤ 50 := by
    unfold nrxSlots
    split <;> omega
  constructor <;> omega

/-- Every feasible path can skip this row or take it, spending its cost,
retaining the same compatible mask and consuming its available children. -/
theorem ner_split (ok : nerPossible b h L O A ((p,c,C)::R) e r F) :
    nerPossible b h L O A R e r F ∨
      (c ≤ e ∧ p ∉ A ∧ (∀ q ∈ C, q ∈ F) ∧
        nerPossible b h L O A R (e-c) (r * nrxPart p) (insert p (F \ C.toFinset))) := by
  obtain ⟨ctx, asc, X, Y, used, dis, pend, free, spent, ratio⟩ := ok
  obtain ⟨sorted, tail⟩ := List.pairwise_cons.mp asc
  have next := ner_pending pend
  by_cases hit : p ∈ X
  · right
    have sub : Y ∪ X ⊆ O := by rw [used]; exact filter_subset _ _
    have pm := sub (mem_union_right Y hit)
    have miss : p ∉ A := fun m => disjoint_left.mp ctx.dis (List.mem_toFinset.mpr m) pm
    have fresh : p ∉ Y := fun m => disjoint_left.mp dis m hit
    obtain ⟨cost, kids⟩ := ner_head pend sorted hit
    have room := (ner_budget ctx used dis spent).1
    have sum := add_sum_erase X branchCost hit
    have le : c ≤ e := by omega
    have more := ner_free_step (B := C.toFinset) ctx.sep (subset_union_left.trans sub) free pm
      (fun q qm => (kids q (List.mem_toFinset.mp qm)).2.2)
    refine ⟨le, miss, ner_children pend sorted hit used (filter_subset _ _) dis free,
      ctx, tail, X.erase p, insert p Y, ?_, ?_, next, more, ?_, ?_⟩
    · rw [←used]
      ext q
      by_cases eq : q = p <;> simp [eq, hit]
    · refine disjoint_left.mpr fun q ym xm => ?_
      obtain ⟨ne, inside⟩ := mem_erase.mp xm
      exact disjoint_left.mp dis ((mem_insert.mp ym).resolve_left ne) inside
    · rw [sum_insert fresh, cost]
      omega
    rw [ratio, nrxPart, arnRatio, arnRatio, prod_insert fresh, mul_comm]
  left
  rw [erase_eq_of_notMem hit] at next
  exact ⟨ctx, tail, X, Y, used, dis, next, free, spent, ratio⟩

/-- At the end of the prefix the eleven reserved slots rejoin the budget.
F still contains every selected child needed by any later outside parent. -/
theorem ner_leaf (ok : nerPossible b h L O A [] e r F) :
    let W := nrxPrefix O L
    r = arnRatio W ∧ nerFree O W F ∧
      (∑ q ∈ W, branchCost q) + (if b then 6 else 0) + 5 + (e+11) = fmtBits h ∧
      ∀ p ∈ O \ W, L ≤ p := by
  obtain ⟨ctx, _, X, Y, used, _, pend, free, spent, ratio⟩ := ok
  have empty : X = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p pm
    obtain ⟨C, hit, _⟩ := pend p pm
    exact List.not_mem_nil hit
  rw [empty, union_empty] at used
  subst Y
  refine ⟨ratio, free, ?_, nrx_lower O L⟩
  have base := ctx.base
  have reserve : (if b then 22 else 16) = (if b then 6 else 0) + 5 + 11 := by
    cases b <;> decide
  rw [nrxSlots] at spent
  omega

#print axioms ner_start
#print axioms ner_budget
#print axioms ner_split
#print axioms ner_leaf

end FiveSeedForest
