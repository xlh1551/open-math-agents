import CloverWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r K : ℕ} {S : Finset ℕ} {a : Bool}

theorem clv_parent (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (row : clvParentRow q K r)
    (qm : q ∈ clvV n S a) : r ∈ clvV n S a := by
  have test : 2 ≤ K ∧ clvHigh a < clvGain q K * clvLow a := by
    rcases row with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      cases a <;> decide +kernel
  by_contra miss
  have C := clv_closed D ha
  have gt := (ced_spec D (C.1 qm)).1.one_lt
  have pos : 0 ≤ clvGain q K :=
    (div_pos (clv_positive gt test.1) (chr_pos false gt)).le
  have bound := clv_weight D C qm test.1 (fun _ pm _ eq least =>
    clv_limit D C row miss pm qm eq least)
  exact test.2.not_ge (((mul_le_mul_of_nonneg_left (clv_low D large ha) pos).trans bound).trans
    (clv_high D large ha))

def clvForced : Finset ℕ := {7,13,31,37,43,61,67,73,103,127,157}

/-- Forced vertices at every cost, for both supports and both alternatives
for the exponent of 11. -/
theorem clv_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    clvForced ⊆ clvU n S := by
  let a := decide (n.factorization 11 = 2)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have sub : clvV n S a ⊆ clvU n S := sdiff_subset
  have first (q : ℕ) (h : q ∈ ([7,31,37,43,67] : List ℕ)) : q ∈ clvU n S :=
    (mem_filter.mp (clv_first D large h)).1
  have later (q : ℕ) (h : q ∈ ([127,157] : List ℕ)) : q ∈ clvU n S :=
    sub (mem_filter.mp (clv_more D large ha h)).1
  have seven : 7 ∈ clvV n S a := mem_sdiff.mpr
    ⟨first 7 (by decide), by cases a <;> decide⟩
  have thirty : 37 ∈ clvV n S a := mem_sdiff.mpr
    ⟨first 37 (by decide), by cases a <;> decide⟩
  have h13 : 13 ∈ clvV n S a := clv_parent (K := 8) D large ha (Or.inl ⟨rfl,rfl,rfl⟩) seven
  have h73 : 73 ∈ clvV n S a :=
    clv_parent (K := 32) D large ha (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) thirty
  have h103 : 103 ∈ clvV n S a :=
    clv_parent (K := 44) D large ha (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))) h13
  have h61 : 61 ∈ clvU n S := by
    by_cases on : a = true
    · exact (clv_pair D ha).1 (by rw [on]; decide)
    have m : 31 ∈ clvV n S a :=
      mem_sdiff.mpr ⟨first 31 (by decide), by rw [clvDrop, if_neg on]; simp⟩
    exact sub (clv_parent (K := 8) D large ha (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) m)
  simp only [clvForced, insert_subset_iff, singleton_subset_iff]
  exact ⟨sub seven, sub h13, first 31 (by decide), sub thirty, first 43 (by decide),
    h61, first 67 (by decide), sub h73, sub h103, later 127 (by decide), later 157 (by decide)⟩

theorem clv_17 (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    256 ∣ n.factorization 17 := by
  have sm : 17 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have hit : 13 ∈ clvU n S := clv_forced D large (by decide)
  apply cst_17 D sm
  by_contra bad
  exact (chc_exception D bad).2.2.2
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase hit)).1)

theorem clv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    6 ≤ oddCost S (sourceForest n S 2) ∧
    (∀ q ∈ clvForced, q ∣ n) ∧ (∀ s ∈ S.erase 11, 256 ∣ n.factorization s) := by
  refine ⟨cle_complete D large, ?_, ?_⟩
  · intro q qm
    exact Nat.dvd_of_mem_primeFactors
      (mem_filter.mp (mem_of_mem_erase (clv_forced D large qm))).1
  intro s sm
  by_cases e : s = 17
  · exact e.symm ▸ clv_17 D large
  exact cst_high D s (mem_erase.mpr ⟨e, sm⟩)

#print axioms clv_parent
#print axioms clv_forced
#print axioms clv_17
#print axioms clv_complete

end FiveSeedForest
