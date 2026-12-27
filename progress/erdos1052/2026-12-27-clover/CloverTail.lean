import CloverLists

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V L : Finset ℕ}

/-- All eligible small terminals, including the four pure powers of two
after shifting. -/
def clvList (S : Finset ℕ) := 7 :: 31 :: 127 :: 8191 :: citSelect S
def clvZ (S : Finset ℕ) := (clvList S).toFinset
def clvR (S : Finset ℕ) : ℚ := if 41 ∈ S then 147/100000 else 142/100000

theorem clv_small (D : Data n S) (C : chrClosed n S V)
    (leaf : q ∈ arn_terminals V) (small : q+1 ≤ 8192) : q ∈ clvZ S := by
  by_cases paid : ∃ s ∈ S, s ∣ q+1
  · have hit := (cit_hit D (cis_eligible D C leaf paid)).resolve_right small.not_gt
    simp only [clvZ, clvList, List.toFinset_cons]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hit)))
  obtain ⟨pr, res⟩ := ced_spec D (C.1 (mem_filter.mp leaf).1)
  have supp := chr_support D C leaf
  have same : (q+1).primeFactors = {2} := by
    ext p
    constructor
    · intro pm
      rcases mem_insert.mp (supp pm) with eq|sm
      · exact mem_singleton.mpr eq
      exact (paid ⟨p, sm, Nat.dvd_of_mem_primeFactors pm⟩).elim
    intro pm
    rw [mem_singleton.mp pm]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, Nat.succ_ne_zero q⟩
  let v := (q+1).factorization 2
  have form : q+1 = 2^v := by
    have eq := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    rwa [same, prod_singleton] at eq
  have lt : v < 14 := by
    by_contra! h
    have lo : 2^14 ≤ q+1 := by rw [form]; exact Nat.pow_le_pow_right (by decide) h
    omega
  have test : ∀ j ∈ List.range 14, 1 < 2^j-1 → (2^j-1)%6 = 1 →
      cspSieve (2^j-1) = true → 2^j-1 ∈ ([7,31,127,8191] : List ℕ) := by decide +kernel
  have hit := test v (List.mem_range.mpr lt)
  rw [←form, Nat.add_sub_cancel] at hit
  have first := hit pr.one_lt res (csp_sieve pr)
  apply List.mem_toFinset.mpr
  simp only [clvList, List.mem_cons, List.not_mem_nil, or_false] at first ⊢
  tauto

/-- Charge the auxiliary list once against the same Euler product as all
the large terminal shifts. No enumeration of the large terminals is needed. -/
theorem clv_remainder (D : Data n S) (C : chrClosed n S V) (sub : L ⊆ arn_terminals V)
    (big : ∀ q ∈ L, 8192 < q+1) : (∑ q ∈ L, (1:ℚ)/(q+1)) ≤ clvR S := by
  obtain ⟨E, good, high⟩ := clv_excess D
  let X := L.image (fun q => q+1)
  have dis : Disjoint E X := by
    apply disjoint_left.mpr
    intro y ym h
    obtain ⟨q, qm, rfl⟩ := mem_image.mp h
    obtain ⟨pr, res⟩ := ced_spec D (C.1 (mem_filter.mp (sub qm)).1)
    exact (good _ ym).2.2.2 (big q qm) (by omega) (by simpa using pr)
  have ok : ∀ y ∈ E ∪ X, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 S := by
    intro y ym
    rcases mem_union.mp ym with ey|xy
    · exact ⟨(good y ey).1, (good y ey).2.1, (good y ey).2.2.1⟩
    obtain ⟨q, qm, rfl⟩ := mem_image.mp xy
    have mod := (ced_spec D (C.1 (mem_filter.mp (sub qm)).1)).2
    exact ⟨Nat.succ_pos q, by omega, chr_support D C (sub qm)⟩
  have harm := clv_harmonic D ok
  have inj : Function.Injective (fun q : ℕ => q+1) := fun _ _ eq => Nat.add_right_cancel eq
  rw [sum_union dis] at harm
  unfold X at harm
  rw [sum_image inj.injOn] at harm
  simp only [Nat.cast_add, Nat.cast_one] at harm
  exact (le_sub_iff_add_le'.mpr harm).trans high

theorem clv_tail (D : Data n S) (C : chrClosed n S V) (sub : L ⊆ arn_terminals V)
    (big : ∀ q ∈ L, 8192 < q+1) : 1-2*clvR S ≤ ∏ q ∈ L, chrY false q := by
  have hit := clv_remainder D C sub big
  apply le_trans _ (cis_deficit (fun q h => (ced_spec D (C.1 (mem_filter.mp (sub h)).1)).1.one_lt))
  linarith only [hit]

#print axioms clv_small
#print axioms clv_remainder
#print axioms clv_tail

end FiveSeedForest
