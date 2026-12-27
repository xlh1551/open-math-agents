import ElecampaneRows
import ElecampaneSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {a : Bool}

/-- In the low case all shifts divisible by 11 have one of two listed
keys. Thus 11 drops out of the Euler product for the unlisted shifts. -/
theorem elc_unlisted (supp : (q+1).primeFactors ⊆ insert 2 (crlLabels 41))
    (miss : cwlKey a q ∉ elcZ a) :
    q ∉ elcZ a ∧ (q+1).primeFactors ⊆ insert 2 (elcA a) := by
  cases a with
  | false => exact ⟨by simpa [cwlKey] using miss, supp⟩
  | true =>
    have away : ¬11 ∣ q+1 := by
      intro dv
      apply miss
      by_cases eq : q = 43
      · rw [eq]
        decide +kernel
      rw [cwlKey, if_pos ⟨rfl, eq, dv⟩]
      decide +kernel
    refine ⟨by simpa [cwlKey, away] using miss, ?_⟩
    have sub : (insert 2 (crlLabels 41)).erase 11 ⊆ insert 2 (elcA true) := by decide
    intro p pm
    apply sub
    refine mem_erase.mpr ⟨?_, supp pm⟩
    rintro rfl
    exact away (Nat.dvd_of_mem_primeFactors pm)

/-- Charge the excluded ledger and the distinct unlisted shifts to a
single reciprocal sum over even integers with the specified support. -/
theorem elc_remainder (D : Data n S) (e : S = crlLabels 41)
    (C : chrClosed n S (clvV n S true))
    (sub : L ⊆ arn_terminals (clvV n S true))
    (miss : ∀ q ∈ L, cwlKey a q ∉ elcZ a) :
    (∑ q ∈ L, (1:ℚ)/(q+1)) ≤ elcR a := by
  obtain ⟨E, good, high⟩ := elc_excess a
  have info (q : ℕ) (qm : q ∈ L) :
      q ∉ elcZ a ∧ (q+1).primeFactors ⊆ insert 2 (elcA a) := by
    have supp := chr_support D C (sub qm)
    rw [e] at supp
    exact elc_unlisted supp (miss q qm)
  let X := L.image (fun q => q+1)
  have dis : Disjoint E X := by
    apply disjoint_left.mpr
    intro y ym h
    obtain ⟨q, qm, rfl⟩ := mem_image.mp h
    have here := (mem_filter.mp (sub qm)).1
    obtain ⟨pr, res⟩ := ced_spec D (C.1 here)
    have lo := pr.one_lt
    have ne : q ≠ 31 := fun eq => (mem_sdiff.mp here).2 (eq.symm ▸
      (by decide : 31 ∈ clvDrop true))
    exact (good _ ym).2.2.2 (by omega) (by omega) (by omega)
      (by simpa using (info q qm).1) (by simpa using pr)
  have ok : ∀ y ∈ E ∪ X, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 (elcA a) := by
    intro y ym
    rcases mem_union.mp ym with ey|xy
    · exact ⟨(good y ey).1, (good y ey).2.1, (good y ey).2.2.1⟩
    obtain ⟨q, qm, rfl⟩ := mem_image.mp xy
    have mod := (ced_spec D (C.1 (mem_filter.mp (sub qm)).1)).2
    exact ⟨Nat.succ_pos q, by omega, (info q qm).2⟩
  have odd : 2 ∉ elcA a := by cases a <;> decide
  have prime : ∀ p ∈ elcA a, p.Prime := by cases a <;> decide +kernel
  have harm := clv_even odd prime ok
  have inj : Function.Injective (fun q : ℕ => q+1) := fun _ _ eq => Nat.add_right_cancel eq
  rw [sum_union dis] at harm
  unfold X at harm
  rw [sum_image inj.injOn] at harm
  simp only [Nat.cast_add, Nat.cast_one] at harm
  exact (le_sub_iff_add_le'.mpr harm).trans high

theorem elc_tail (D : Data n S) (e : S = crlLabels 41)
    (C : chrClosed n S (clvV n S true))
    (sub : L ⊆ arn_terminals (clvV n S true))
    (miss : ∀ q ∈ L, cwlKey a q ∉ elcZ a) :
    1-2*elcR a ≤ ∏ q ∈ L, ctiY false q := by
  have hit := elc_remainder D e C sub miss
  apply le_trans _ (cto_deficit (fun _ h => (ced_spec D (C.1 (mem_filter.mp (sub h)).1)).1.one_lt))
  linarith only [hit]

#print axioms elc_unlisted
#print axioms elc_remainder
#print axioms elc_tail

end FiveSeedForest
