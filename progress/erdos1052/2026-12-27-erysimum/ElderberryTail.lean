import ElderberryRows
import ElderberrySplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L W : Finset ℕ} {i a b : Bool}

/-- In the low case all shifts divisible by 11 have one of two listed
keys. Thus 11 drops out of the Euler product for the unlisted shifts. -/
theorem eld_unlisted (mode : eldMode i a b)
    (supp : (q+1).primeFactors ⊆ insert 2 (crlLabels (if i then 41 else 53)))
    (miss : cwlKey a q ∉ eldZ i a) :
    q ∉ eldZ i a ∧ (q+1).primeFactors ⊆ insert 2 (eldA i a) := by
  cases a with
  | false => exact ⟨by simpa [cwlKey] using miss, supp⟩
  | true =>
    have ni : i = false := Bool.eq_false_iff.mpr (fun on =>
      Bool.false_ne_true ((mode.1 on).symm.trans (mode.2 rfl)))
    subst i
    have away : ¬11 ∣ q+1 := by
      intro dv
      apply miss
      by_cases eq : q = 43
      · rw [eq]
        decide +kernel
      rw [cwlKey, if_pos ⟨rfl, eq, dv⟩]
      decide +kernel
    refine ⟨by simpa [cwlKey, away] using miss, ?_⟩
    have sub : (insert 2 (crlLabels 53)).erase 11 ⊆ insert 2 (eldA false true) := by decide
    intro p pm
    apply sub
    refine mem_erase.mpr ⟨?_, supp pm⟩
    rintro rfl
    exact away (Nat.dvd_of_mem_primeFactors pm)

/-- Charge the excluded ledger and the distinct unlisted shifts to a
single reciprocal sum over even integers with the specified support. -/
theorem eld_remainder (D : Data n S) (e : S = crlLabels (if i then 41 else 53))
    (mode : eldMode i a b) (C : chrClosed n S W)
    (sub : L ⊆ arn_terminals W)
    (miss : ∀ q ∈ L, cwlKey a q ∉ eldZ i a) :
    (∑ q ∈ L, (1:ℚ)/(q+1)) ≤ eldR i a := by
  obtain ⟨E, good, high⟩ := eld_excess i a
  have info (q : ℕ) (qm : q ∈ L) :
      q ∉ eldZ i a ∧ (q+1).primeFactors ⊆ insert 2 (eldA i a) := by
    have supp := chr_support D C (sub qm)
    rw [e] at supp
    exact eld_unlisted mode supp (miss q qm)
  let X := L.image (fun q => q+1)
  have dis : Disjoint E X := by
    apply disjoint_left.mpr
    intro y ym h
    obtain ⟨q, qm, rfl⟩ := mem_image.mp h
    have here := (mem_filter.mp (sub qm)).1
    obtain ⟨pr, res⟩ := ced_spec D (C.1 here)
    have lo := pr.one_lt
    exact (good _ ym).2.2.2 (by omega) (by omega)
      (by simpa using (info q qm).1) (by simpa using pr)
  have ok : ∀ y ∈ E ∪ X, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 (eldA i a) := by
    intro y ym
    rcases mem_union.mp ym with ey|xy
    · exact ⟨(good y ey).1, (good y ey).2.1, (good y ey).2.2.1⟩
    obtain ⟨q, qm, rfl⟩ := mem_image.mp xy
    have mod := (ced_spec D (C.1 (mem_filter.mp (sub qm)).1)).2
    exact ⟨Nat.succ_pos q, by omega, (info q qm).2⟩
  have odd : 2 ∉ eldA i a := by cases i <;> cases a <;> decide
  have prime : ∀ p ∈ eldA i a, p.Prime := by cases i <;> cases a <;> decide +kernel
  have harm := clv_even odd prime ok
  have inj : Function.Injective (fun q : ℕ => q+1) := fun _ _ eq => Nat.add_right_cancel eq
  rw [sum_union dis] at harm
  unfold X at harm
  rw [sum_image inj.injOn] at harm
  simp only [Nat.cast_add, Nat.cast_one] at harm
  exact (le_sub_iff_add_le'.mpr harm).trans high

theorem eld_tail (D : Data n S) (e : S = crlLabels (if i then 41 else 53))
    (mode : eldMode i a b) (C : chrClosed n S W)
    (sub : L ⊆ arn_terminals W)
    (miss : ∀ q ∈ L, cwlKey a q ∉ eldZ i a) :
    1-2*eldR i a ≤ ∏ q ∈ L, ctiY false q := by
  have hit := eld_remainder D e mode C sub miss
  apply le_trans _ (cto_deficit (fun _ h => (ced_spec D (C.1 (mem_filter.mp (sub h)).1)).1.one_lt))
  linarith only [hit]

#print axioms eld_unlisted
#print axioms eld_remainder
#print axioms eld_tail

end FiveSeedForest
