import Wallflower53Filter

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

abbrev WlfVisit := ℕ → List ℕ → Bool

/-- Split the pool into consumed factors, multiplying x, and
unconsumed factors, accumulated on R. Stop beyond the shift bound. -/
def wlfSelect (cap : ℕ) (visit : WlfVisit) (pool : List ℕ) : WlfVisit :=
  pool.foldr (fun p (f : WlfVisit) x R =>
    f x (p::R) && (decide (cap < x*p) || f (x*p) R)) visit

variable {cap x : ℕ} {visit : WlfVisit} {D : Finset ℕ} {R : List ℕ}

/-- Every subset with positive product inside the bound reaches a
successful visit with all the unused factors still available. -/
theorem wlf_select (pool : List ℕ) (sub : D ⊆ pool.toFinset)
    (pos : 0 < x * ∏ q ∈ D, q) (small : x * (∏ q ∈ D, q) ≤ cap)
    (test : wlfSelect cap visit pool x R = true) :
    ∃ B : List ℕ, (pool.toFinset \ D) ∪ R.toFinset ⊆ B.toFinset ∧
      visit (x * ∏ q ∈ D, q) B = true := by
  induction pool generalizing D x R with
  | nil =>
    have nil : D = ∅ := by simpa using sub
    refine ⟨R, ?_, ?_⟩
    · simp
    rw [nil, prod_empty, mul_one]
    exact test
  | cons p pool ih =>
    change (wlfSelect cap visit pool x (p::R) &&
      (decide (cap < x*p) || wlfSelect cap visit pool (x*p) R)) = true at test
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
    obtain ⟨skip, take⟩ := test
    rw [List.toFinset_cons] at sub ⊢
    by_cases used : p ∈ D
    · have rest : D.erase p ⊆ pool.toFinset := by
        intro q qm
        obtain ⟨miss, hit⟩ := mem_erase.mp qm
        exact (mem_insert.mp (sub hit)).resolve_left miss
      rw [←mul_prod_erase _ _ used, ←mul_assoc] at pos small ⊢
      have bound : x*p ≤ cap :=
        (Nat.le_of_dvd pos (dvd_mul_right _ _)).trans small
      have ok := take.resolve_left (not_lt_of_ge bound)
      obtain ⟨B, inc, pass⟩ := ih rest pos small ok
      refine ⟨B, ?_, pass⟩
      intro q qm
      apply inc
      rcases mem_union.mp qm with key | extra
      · obtain ⟨whereq, miss⟩ := mem_sdiff.mp key
        have ne : q ≠ p := fun eq => miss (eq.symm ▸ used)
        exact mem_union_left _ (mem_sdiff.mpr
          ⟨(mem_insert.mp whereq).resolve_left ne, fun h => miss (mem_of_mem_erase h)⟩)
      exact mem_union_right _ extra
    have rest : D ⊆ pool.toFinset := by
      intro q qm
      exact (mem_insert.mp (sub qm)).resolve_left (fun eq => used (eq ▸ qm))
    obtain ⟨B, inc, pass⟩ := ih rest pos small skip
    refine ⟨B, ?_, pass⟩
    intro q qm
    apply inc
    rw [List.toFinset_cons]
    simp only [mem_union, mem_sdiff, mem_insert] at qm ⊢
    tauto

#print axioms wlf_select

end FiveSeedForest
