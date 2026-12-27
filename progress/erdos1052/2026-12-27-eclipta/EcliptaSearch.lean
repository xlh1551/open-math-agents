import EcliptaOutside

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def eclCosts (rows : List EclRow) : List (ℕ × ℕ) :=
  rows.map fun x => (x.1, x.2.1)

abbrev eclLast (U r : ℚ) (d : ℕ) : Prop :=
  (U/r).den * (2^20)^d ≤ 2^207 → 1 ≤ d ∧
    r*(58000/58001)^(d-1)*(1048576/1048577)^10 ≤ U*(1+1/2^500)

abbrev eclKeep (U r : ℚ) (d : ℕ) (rows : List EclRow) : Prop :=
  U < r ∧ r * ecpSuffix (eclCosts rows) d * (58000/58001)^9 ≤ U * (1+1/2^500)

/-- A branch can include a candidate only if it can pay its cost and all
its recorded children are still available. -/
def eclWalk (U : ℚ) : List EclRow → ℚ → ℕ → Finset ℕ → Bool
  | [], r, d, _ => decide (eclKeep U r d [] ∧ eclLast U r d)
  | (p,c,C) :: ps, r, d, F =>
    decide (eclKeep U r d ((p,c,C) :: ps)) &&
    (eclWalk U ps r d F ||
      (decide (c ≤ d ∧ ∀ q ∈ C, q ∈ F) &&
        eclWalk U ps ((p:ℚ)/(p+1) * r) (d-c) (insert p (F \ C.toFinset))))

abbrev eclPending (W X : Finset ℕ) (ps : List EclRow) : Prop :=
  ∀ p ∈ X, ∃ C, (p,branchCost p,C) ∈ ps ∧ ∀ q ∈ C, q ∈ W ∧ q < p ∧ q ∣ p+1

abbrev eclFree (X Y F : Finset ℕ) : Prop :=
  ∀ p ∈ X, ∀ q ∈ Y, q ∣ p+1 → q ∈ F

variable {W X Y F : Finset ℕ} {ps : List EclRow} {p c : ℕ} {C : List ℕ}

theorem ecl_pending_tail (pend : eclPending W X ((p,c,C) :: ps)) :
    eclPending W (X.erase p) ps := by
  intro q qm
  obtain ⟨ne, inside⟩ := mem_erase.mp qm
  obtain ⟨D, hit, ok⟩ := pend q inside
  exact ⟨D, (List.mem_cons.mp hit).resolve_left (fun h => ne (congrArg Prod.fst h)), ok⟩

theorem ecl_head (pend : eclPending W X ((p,c,C) :: ps))
    (sorted : ∀ y ∈ ps, p < y.1) (member : p ∈ X) :
    branchCost p = c ∧ ∀ q ∈ C, q ∈ W ∧ q < p ∧ q ∣ p+1 := by
  obtain ⟨D, hit, ok⟩ := pend p member
  rcases List.mem_cons.mp hit with h|h
  · obtain ⟨hc, he⟩ := Prod.mk.inj (Prod.mk.inj h).2
    exact ⟨hc, he ▸ ok⟩
  exact (lt_irrefl p (sorted _ h)).elim

theorem ecl_children (pend : eclPending W X ((p,c,C) :: ps))
    (sorted : ∀ y ∈ ps, p < y.1) (member : p ∈ X)
    (used : Y ∪ X = W) (free : eclFree X Y F) :
    ∀ q ∈ C, q ∈ F := by
  intro q qm
  obtain ⟨all, lt, dv⟩ := (ecl_head pend sorted member).2 q qm
  rw [←used] at all
  apply free p member q _ dv
  rcases mem_union.mp all with before|after
  · exact before
  obtain ⟨D, hit, _⟩ := ecl_pending_tail pend q (mem_erase.mpr ⟨lt.ne,after⟩)
  exact (lt.asymm (sorted _ hit)).elim

theorem ecl_advance (sep : eclSep W) (pend : eclPending W X ((p,c,C) :: ps))
    (sorted : ∀ y ∈ ps, p < y.1) (member : p ∈ X)
    (used : Y ∪ X = W) (free : eclFree X Y F) :
    eclFree (X.erase p) (insert p Y) (insert p (F \ C.toFinset)) := by
  intro s sm q qm dv
  obtain ⟨ne, inside⟩ := mem_erase.mp sm
  rcases mem_insert.mp qm with rfl|before
  · exact mem_insert_self _ _
  refine mem_insert_of_mem (mem_sdiff.mpr ⟨free s inside q before dv, ?_⟩)
  intro taken
  obtain ⟨all, _, prev⟩ := (ecl_head pend sorted member).2 q (List.mem_toFinset.mp taken)
  have sub : X ⊆ W := by rw [←used]; exact subset_union_right
  exact ne (sep s (sub inside) p (sub member) q all dv prev)

theorem ecl_cover_costs (pend : eclPending W X ps) :
    ∀ p ∈ X, (p,branchCost p) ∈ eclCosts ps := by
  intro p pm
  obtain ⟨D, hit, _⟩ := pend p pm
  exact List.mem_map.mpr ⟨(p,branchCost p,D),hit,rfl⟩

theorem ecl_walk {U : ℚ} (sep : eclSep W) (lo : U < arnRatio W)
    (ps : List EclRow) (asc : ps.Pairwise (fun a b => a.1 < b.1))
    (X Y F : Finset ℕ) (d : ℕ) (pend : eclPending W X ps)
    (used : Y ∪ X = W) (dis : Disjoint Y X) (free : eclFree X Y F)
    (budget : (∑ q ∈ X, branchCost q) ≤ d)
    (hi : arnRatio W * (58000/58001)^(d - (∑ q ∈ X, branchCost q) + 9) ≤ U*(1+1/2^500))
    (last : eclLast U (arnRatio W) (d - ∑ q ∈ X, branchCost q)) :
    eclWalk U ps (arnRatio Y) d F = true := by
  induction ps generalizing X Y F d with
  | nil =>
    have keep := ecp_prune _ Y X d U dis (ecl_cover_costs pend) budget
      (by rw [used]; exact lo) (by rw [used]; exact hi)
    have empty : X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q qm
      obtain ⟨D, hit, _⟩ := pend q qm
      exact List.not_mem_nil hit
    rw [eclWalk, decide_eq_true_eq]
    subst X
    rw [union_empty] at used
    rw [sum_empty, Nat.sub_zero, ←used] at last
    exact ⟨keep, last⟩
  | cons a ps ih =>
    obtain ⟨p,c,C⟩ := a
    have keep := ecp_prune _ Y X d U dis (ecl_cover_costs pend) budget
      (by rw [used]; exact lo) (by rw [used]; exact hi)
    rw [eclWalk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨keep, ?_⟩
    obtain ⟨sorted, tail⟩ := List.pairwise_cons.mp asc
    have next := ecl_pending_tail pend
    by_cases hit : p ∈ X
    · right
      rw [Bool.and_eq_true, decide_eq_true_eq]
      have eq := (ecl_head pend sorted hit).1
      have cost := add_sum_erase X branchCost hit
      have size : (∑ q ∈ X.erase p, branchCost q) ≤ d-c := by omega
      have sub : d-c-(∑ q ∈ X.erase p, branchCost q) = d-(∑ q ∈ X, branchCost q) := by omega
      have fresh : p ∉ Y := fun h => disjoint_left.mp dis h hit
      have both : insert p Y ∪ X.erase p = W := by
        rw [←used]
        ext q
        by_cases h : q = p <;> simp [h,hit]
      have split : Disjoint (insert p Y) (X.erase p) := by
        refine disjoint_left.mpr fun q ym xm => ?_
        obtain ⟨ne, inside⟩ := mem_erase.mp xm
        exact disjoint_left.mp dis ((mem_insert.mp ym).resolve_left ne) inside
      have ratio : arnRatio (insert p Y) = (p:ℚ)/(p+1) * arnRatio Y := by
        unfold arnRatio
        rw [prod_insert fresh]
      refine ⟨⟨by omega,ecl_children pend sorted hit used free⟩, ?_⟩
      rw [←ratio]
      exact ih tail _ _ _ _ next both split (ecl_advance sep pend sorted hit used free)
        size (by rw [sub]; exact hi) (by rw [sub]; exact last)
    left
    rw [erase_eq_of_notMem hit] at next
    exact ih tail X Y F d next used dis free budget hi last

def eclSearch (b : Bool) (v : ChvVector) (ps : List EclRow) : Bool :=
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  eclWalk (ecpU b m M) ps 1 (m - (if b then 20 else 14)) ∅

theorem ecl_search {b : Bool} {v : ChvVector} (test : ecpTests b v W) (sep : eclSep W)
    (cover : eclCover W ps) (asc : ps.Pairwise (fun a b => a.1 < b.1)) :
    eclSearch b v ps = true := by
  obtain ⟨budget,lo,hi,last⟩ := test
  have h := ecl_walk sep lo ps asc W ∅ ∅
    (Nat.log2 (chvProduct 53 v)+1 - (if b then 20 else 14)) cover
    (empty_union W) (by simp) (by simp [eclFree]) (by omega) hi last
  simpa only [eclSearch, arnRatio, prod_empty] using h

#print axioms ecl_pending_tail
#print axioms ecl_head
#print axioms ecl_children
#print axioms ecl_advance
#print axioms ecl_cover_costs
#print axioms ecl_walk
#print axioms ecl_search

end FiveSeedForest
