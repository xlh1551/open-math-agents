import EremurusTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open ErmMode

variable {n q : ℕ} {S L W : Finset ℕ} {m : ErmMode}

def ermLabels (m : ErmMode) := crlLabels (if ermFirst m then 41 else 53)

theorem erm_gt (m : ErmMode) : ∀ q ∈ ermPool m, 1 < q := by
  cases m <;> decide +kernel

theorem erm_miss (e : S = ermLabels m)
    (supp : (q+1).primeFactors ⊆ insert 2 S)
    (away : ermPair m = true → q ≠ 31)
    (miss : cwlKey (ermLow m) q ∉ ermPool m) :
    q ∉ eldZ (ermFirst m) (ermLow m) ∧
    (q+1).primeFactors ⊆ insert 2 (eldA (ermFirst m) (ermLow m)) := by
  have clean : ¬(ermLow m = true ∧ q ≠ 43 ∧ 11 ∣ q+1) := by
    intro h
    apply miss
    rw [cwlKey, if_pos h]
    cases m <;> decide +kernel
  rw [cwlKey, if_neg clean] at miss
  constructor
  · intro qm
    apply miss
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp qm, decide_eq_true_iff.mpr away⟩)
  rw [e] at supp
  cases m with
  | fortyOne => exact supp
  | middle => exact supp
  | high => exact supp
  | low =>
    have ne : q ≠ 43 := by
      rintro rfl
      exact miss (by decide +kernel)
    have free : ¬11 ∣ q+1 := fun h => clean ⟨rfl,ne,h⟩
    have sub : (insert 2 (ermLabels low)).erase 11 ⊆ insert 2 (eldA false true) := by decide
    exact fun _ pm => sub (mem_erase.mpr
      ⟨fun eq => free (eq ▸ Nat.dvd_of_mem_primeFactors pm), supp pm⟩)

theorem erm_tail (D : Data n S) (e : S = ermLabels m)
    (C : chrClosed n S W) (away : ermPair m = true → 31 ∉ W)
    (sub : L ⊆ arn_terminals W) (miss : ∀ q ∈ L, cwlKey (ermLow m) q ∉ ermPool m) :
    1-2*ermR m ≤ ∏ q ∈ L, ctiY false q := by
  have info (q : ℕ) (qm : q ∈ L) :=
    erm_miss e (chr_support D C (sub qm))
      (fun hb eq => away hb (eq ▸ (mem_filter.mp (sub qm)).1)) (miss q qm)
  by_cases basic : m = fortyOne ∨ m = low
  · obtain ⟨E, good, highSum⟩ := eld_excess (ermFirst m) (ermLow m)
    let X := L.image (fun q => q+1)
    have dis : Disjoint E X := by
      apply disjoint_left.mpr
      intro y ym h
      obtain ⟨q, qm, rfl⟩ := mem_image.mp h
      obtain ⟨pr, res⟩ := ced_spec D (C.1 (mem_filter.mp (sub qm)).1)
      have lo := pr.one_lt
      exact (good _ ym).2.2.2 (by omega) (by omega)
        (by simpa using (info q qm).1) (by simpa using pr)
    have ok : ∀ y ∈ E ∪ X, 0 < y ∧ 2 ∣ y ∧
        y.primeFactors ⊆ insert 2 (eldA (ermFirst m) (ermLow m)) := by
      intro y ym
      rcases mem_union.mp ym with ey|xy
      · exact ⟨(good y ey).1, (good y ey).2.1, (good y ey).2.2.1⟩
      obtain ⟨q, qm, rfl⟩ := mem_image.mp xy
      have res := (ced_spec D (C.1 (mem_filter.mp (sub qm)).1)).2
      exact ⟨Nat.succ_pos q, by omega, (info q qm).2⟩
    have odd : 2 ∉ eldA (ermFirst m) (ermLow m) := by cases m <;> decide
    have prime : ∀ p ∈ eldA (ermFirst m) (ermLow m), p.Prime := by cases m <;> decide +kernel
    have harm := clv_even odd prime ok
    have inj : Function.Injective (fun q : ℕ => q+1) := fun _ _ eq => Nat.add_right_cancel eq
    rw [sum_union dis] at harm
    unfold X at harm
    rw [sum_image inj.injOn] at harm
    simp only [Nat.cast_add, Nat.cast_one] at harm
    have hit := (le_sub_iff_add_le'.mpr harm).trans highSum
    rw [ermR, if_pos basic]
    apply le_trans _ (cto_deficit (fun _ h => (ced_spec D (C.1 (mem_filter.mp (sub h)).1)).1.one_lt))
    linarith only [hit]
  rw [ermR, if_neg basic]
  have flags : ermFirst m = false ∧ ermLow m = false ∧ ermLabels m = crlLabels 53 := by
    cases m with
    | fortyOne => exact (basic (Or.inl rfl)).elim
    | low => exact (basic (Or.inr rfl)).elim
    | middle => exact ⟨rfl,rfl,rfl⟩
    | high => exact ⟨rfl,rfl,rfl⟩
  apply emi_tail D (e.trans flags.2.2) C sub
  intro q qm
  simpa only [flags.1,flags.2.1] using (info q qm).1

#print axioms erm_gt
#print axioms erm_miss
#print axioms erm_tail

end FiveSeedForest
