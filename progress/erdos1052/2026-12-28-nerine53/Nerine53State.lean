import Narcissus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def nerSep (O : Finset ℕ) : Prop :=
  ∀ p ∈ O, ∀ s ∈ O, ∀ q ∈ O, q ∣ p+1 → q ∣ s+1 → p = s

/-- Every child of a future parent that is already selected must be
available. This includes parents beyond the small graph. -/
def nerFree (O Y F : Finset ℕ) : Prop :=
  F ⊆ Y ∧ ∀ p ∈ O \ Y, ∀ q ∈ Y, q ∣ p+1 → q ∈ F

def nerPending (W X : Finset ℕ) (R : List MyxRow) : Prop :=
  ∀ p ∈ X, ∃ C, (p,branchCost p,C) ∈ R ∧ ∀ q ∈ C, q ∈ W ∧ q < p ∧ q ∣ p+1

structure NerContext (b : Bool) (h : ChvVector) (L : ℕ) (O : Finset ℕ) (A : List ℕ) : Prop where
  sep : nerSep O
  dis : Disjoint A.toFinset O
  tests : nrxTests b h L (nrxPrefix O L)
  base : (if b then 22 else 16) ≤ fmtBits h
  cap : fmtBits h ≤ 66

/-- Y is the chosen part of the true prefix, X the part still pending,
and A one fixed mask compatible with the whole outside set. -/
def nerPossible (b : Bool) (h : ChvVector) (L : ℕ) (O : Finset ℕ) (A : List ℕ)
    (R : List MyxRow) (e : ℕ) (r : ℚ) (F : Finset ℕ) : Prop :=
  NerContext b h L O A ∧ R.Pairwise (fun x y => x.1 < y.1) ∧
    ∃ X Y : Finset ℕ, Y ∪ X = nrxPrefix O L ∧ Disjoint Y X ∧
      nerPending (nrxPrefix O L) X R ∧ nerFree O Y F ∧
      (∑ q ∈ Y, branchCost q) + e = nrxSlots b (fmtBits h) ∧ r = arnRatio Y

variable {O W X Y F B : Finset ℕ} {R : List MyxRow} {p c : ℕ} {C : List ℕ}

theorem ner_pending (pend : nerPending W X ((p,c,C)::R)) :
    nerPending W (X.erase p) R := by
  intro q qm
  obtain ⟨ne, member⟩ := mem_erase.mp qm
  obtain ⟨D, hit, kids⟩ := pend q member
  exact ⟨D, (List.mem_cons.mp hit).resolve_left (fun eq => ne (congrArg Prod.fst eq)), kids⟩

theorem ner_head (pend : nerPending W X ((p,c,C)::R))
    (sorted : ∀ y ∈ R, p < y.1) (member : p ∈ X) :
    branchCost p = c ∧ ∀ q ∈ C, q ∈ W ∧ q < p ∧ q ∣ p+1 := by
  obtain ⟨D, hit, kids⟩ := pend p member
  rcases List.mem_cons.mp hit with eq|later
  · obtain ⟨hc, he⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    exact ⟨hc, he ▸ kids⟩
  exact (lt_irrefl p (sorted _ later)).elim

theorem ner_children (pend : nerPending W X ((p,c,C)::R))
    (sorted : ∀ y ∈ R, p < y.1) (member : p ∈ X)
    (used : Y ∪ X = W) (sub : W ⊆ O) (dis : Disjoint Y X) (free : nerFree O Y F) :
    ∀ q ∈ C, q ∈ F := by
  have pm : p ∈ O \ Y := mem_sdiff.mpr
    ⟨sub (used ▸ mem_union_right Y member), fun ym => disjoint_left.mp dis ym member⟩
  intro q qm
  obtain ⟨all, lt, dv⟩ := (ner_head pend sorted member).2 q qm
  apply free.2 p pm q _ dv
  rw [←used] at all
  rcases mem_union.mp all with before|after
  · exact before
  obtain ⟨D, hit, _⟩ := ner_pending pend q (mem_erase.mpr ⟨lt.ne,after⟩)
  exact (lt.asymm (sorted _ hit)).elim

/-- Removing any subset of the children just used is safe, since none
can occur in the shift of a different outside parent. -/
theorem ner_free_step (sep : nerSep O) (sub : Y ⊆ O) (free : nerFree O Y F)
    (pm : p ∈ O) (used : ∀ q ∈ B, q ∣ p+1) :
    nerFree O (insert p Y) (insert p (F \ B)) := by
  constructor
  · exact insert_subset_insert p (sdiff_subset.trans free.1)
  intro s sm q qm dv
  obtain ⟨so, miss⟩ := mem_sdiff.mp sm
  have prev : s ∈ O \ Y := mem_sdiff.mpr ⟨so, fun m => miss (mem_insert_of_mem m)⟩
  rcases mem_insert.mp qm with eq|before
  · exact mem_insert.mpr (Or.inl eq)
  refine mem_insert_of_mem (mem_sdiff.mpr ⟨free.2 s prev q before dv, ?_⟩)
  intro taken
  have eq := sep s so p pm q (sub before) dv (used q taken)
  exact miss (mem_insert.mpr (Or.inl eq))

#print axioms ner_pending
#print axioms ner_head
#print axioms ner_children
#print axioms ner_free_step

end FiveSeedForest
