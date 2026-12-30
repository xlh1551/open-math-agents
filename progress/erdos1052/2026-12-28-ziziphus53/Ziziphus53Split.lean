import Ziziphus53Catalogue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

/-- The unprocessed part X and selected part Y partition the exact prefix.
The spare budget e includes the cost of X but excludes the K large slots. -/
def zzpPossible (K R : ℕ) (O : Finset ℕ) (rows : List MyxRow)
    (e : ℕ) (r : ℚ) (F : Finset ℕ) : Prop :=
  nerSep O ∧ zzpTests K R (nrxPrefix O 58000) ∧
    rows.Pairwise (fun x y => x.1 < y.1) ∧ e ≤ 38 ∧
    ∃ X Y : Finset ℕ, Y ∪ X = nrxPrefix O 58000 ∧ Disjoint Y X ∧
      nerPending (nrxPrefix O 58000) X rows ∧ nerFree O Y F ∧
      (∑ q ∈ Y, branchCost q) + e + K = 55 ∧ r = arnRatio Y

variable {n K R p c e : ℕ} {S O X Y F : Finset ℕ}
    {C : List ℕ} {rows : List MyxRow} {r : ℚ}

theorem zzp_start (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tests : zzpTests K R (nrxPrefix (kdnOutside n S false) 58000)) :
    zzpPossible K R (kdnOutside n S false) zzpRows (38-K) (arnRatio trfBase) trfBase := by
  let O := kdnOutside n S false
  let W := nrxPrefix O 58000
  obtain ⟨sub, pend⟩ := zzp_catalogue D large cost at60
  have budget := tests.1
  have paid := sum_le_sum_of_subset (f := branchCost) sub
  rw [znn_charge] at paid
  have sep : nerSep O := fun _ pm _ sm _ qm => lvd_unique D pm sm qm
  refine ⟨sep, tests, zzp_sorted, Nat.sub_le _ _, W \ trfBase, trfBase, ?_, ?_, pend, ?_, ?_, rfl⟩
  · exact union_sdiff_of_subset sub
  · exact sdiff_disjoint.symm
  · exact ⟨Subset.rfl, fun _ _ _ h _ => h⟩
  rw [znn_charge]
  omega

theorem zzp_budget (tests : zzpTests K R (nrxPrefix O 58000))
    (used : Y ∪ X = nrxPrefix O 58000) (dis : Disjoint Y X)
    (spent : (∑ q ∈ Y, branchCost q) + e + K = 55) :
    (∑ q ∈ X, branchCost q) ≤ e := by
  have cap := tests.1
  rw [←used, sum_union dis] at cap
  omega

/-- Taking a row requires all its listed children to be available. Each
is removed from the available pool by uniqueness of its parent. -/
theorem zzp_split (ok : zzpPossible K R O ((p,c,C)::rows) e r F) :
    zzpPossible K R O rows e r F ∨
      (c ≤ e ∧ (∀ q ∈ C, q ∈ F) ∧
        zzpPossible K R O rows (e-c) (r * nrxPart p) (insert p (F \ C.toFinset))) := by
  obtain ⟨sep, tests, asc, cap, X, Y, used, dis, pend, free, spent, ratio⟩ := ok
  obtain ⟨sorted, tail⟩ := List.pairwise_cons.mp asc
  have next := ner_pending pend
  by_cases hit : p ∈ X
  · right
    have sub : Y ∪ X ⊆ O := by rw [used]; exact filter_subset _ _
    have pm := sub (mem_union_right Y hit)
    have fresh : p ∉ Y := fun m => disjoint_left.mp dis m hit
    obtain ⟨cost, kids⟩ := ner_head pend sorted hit
    have room := zzp_budget tests used dis spent
    have sum := add_sum_erase X branchCost hit
    have le : c ≤ e := by omega
    have more := ner_free_step (B := C.toFinset) sep (subset_union_left.trans sub) free pm
      (fun q qm => (kids q (List.mem_toFinset.mp qm)).2.2)
    refine ⟨le, ner_children pend sorted hit used (filter_subset _ _) dis free,
      sep, tests, tail, (Nat.sub_le _ _).trans cap, X.erase p, insert p Y,
      ?_, ?_, next, more, ?_, ?_⟩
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
  exact ⟨sep, tests, tail, cap, X, Y, used, dis, next, free, spent, ratio⟩

theorem zzp_leaf (ok : zzpPossible K R O [] e r F) :
    nerTail false 60 O (nrxPrefix O 58000) 58000 (e+K) r F := by
  obtain ⟨_, _, _, _, X, Y, used, _, pend, free, spent, ratio⟩ := ok
  have empty : X = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p pm
    obtain ⟨C, hit, _⟩ := pend p pm
    exact List.not_mem_nil hit
  rw [empty, union_empty] at used
  subst Y
  exact ⟨filter_subset _ _, ratio, free, by rw [if_neg Bool.false_ne_true]; omega, nrx_lower O 58000⟩

#print axioms zzp_start
#print axioms zzp_budget
#print axioms zzp_split
#print axioms zzp_leaf

end FiveSeedForest
