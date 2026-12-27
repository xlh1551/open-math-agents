import EvergreenSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W L : Finset ℕ} {a b w : ℕ → ℚ} {l : ℚ}

/-- On a nonterminal it suffices to verify the smooth multiplier case
or the two smallest children. There is no cost for additional children. -/
theorem evg_step (D : Data n S) (C : chrClosed n S W)
    (wp : ∀ q ∈ W, 0 ≤ w q) (ap : ∀ q ∈ W, 0 ≤ a q) (bp : ∀ q ∈ W, 1 ≤ b q)
    (single : ∀ r ∈ W, ∀ q ∈ W, ∀ k : ℕ, r+1 = q*k → k%6 = 2 →
      k.primeFactors ⊆ insert 2 S → 1 ≤ a r * w r * b q)
    (pair : ∀ r ∈ W, ∀ q ∈ W, ∀ p ∈ W, q < p → (r+1 = 2*q*p ∨ 4*q*p ≤ r+1) →
      1 ≤ a r * w r * (b q * b p)) :
    ∀ r ∈ W \ arn_terminals W, 1 ≤ a r * w r * ∏ q ∈ ordinaryChildren W r, b q := by
  obtain ⟨f, _, spec⟩ := chr_injection D C.1
  intro r rm
  let q := f r
  have rw' := (mem_sdiff.mp rm).1
  obtain ⟨qw, dv, least⟩ := spec r rm
  have qm : q ∈ ordinaryChildren W r := mem_filter.mpr ⟨qw, dv⟩
  have use (Y : Finset ℕ) (sub : Y ⊆ ordinaryChildren W r)
      (pay : 1 ≤ a r * w r * ∏ p ∈ Y, b p) :
      1 ≤ a r * w r * ∏ p ∈ ordinaryChildren W r, b p := by
    apply pay.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ap r rw') (wp r rw'))
    exact prod_le_prod_of_subset_of_one_le sub
      (fun _ h => zero_le_one.trans (bp _ (mem_filter.mp (sub h)).1))
      (fun _ h _ => bp _ (mem_filter.mp h).1)
  by_cases only : ∀ p ∈ ordinaryChildren W r, p = q
  · obtain ⟨k, eq, rem, supp⟩ := evg_single D C rw' qm only
    apply use {q} (singleton_subset_iff.mpr qm)
    rw [prod_singleton]
    exact single r rw' q qw k eq rem supp
  push Not at only
  obtain ⟨p, pm, ne⟩ := only
  obtain ⟨pw, hit⟩ := mem_filter.mp pm
  have lt : q < p := lt_of_le_of_ne (least p pw hit) ne.symm
  apply use {q,p} (insert_subset qm (singleton_subset_iff.mpr pm))
  rw [prod_insert (by simpa only [mem_singleton] using ne.symm : q ∉ ({p} : Finset ℕ)), prod_singleton]
  exact pair r rw' q qw p pw lt (evg_double D C rw' qm pm ne.symm)

/-- Price the binary forest with nonterminal label factors and unit
dyadic rate. Singleton edges need only be checked at smooth multipliers. -/
theorem evg_binary (D : Data n S) (C : chrClosed n S W)
    (wp : ∀ q ∈ W, 0 ≤ w q) (ap : ∀ q ∈ W, 0 ≤ a q) (bp : ∀ q ∈ W, 1 ≤ b q)
    (cancel : ∀ q ∈ W, w q * b q = (q:ℚ)/(q+1))
    (single : ∀ r ∈ W, ∀ q ∈ W, ∀ k : ℕ, r+1 = q*k → k%6 = 2 →
      k.primeFactors ⊆ insert 2 S → 1 ≤ a r * w r * b q)
    (pair : ∀ r ∈ W, ∀ q ∈ W, ∀ p ∈ W, q < p → (r+1 = 2*q*p ∨ 4*q*p ≤ r+1) →
      1 ≤ a r * w r * (b q * b p)) :
    (∏ q ∈ arn_terminals W, w q) ≤ (∏ r ∈ W \ arn_terminals W, a r) * arnRatio W := by
  apply (evg_product D C wp ap bp (evg_step D C wp ap bp single pair)).trans
  have eq : (∏ q ∈ W, w q * b q) = arnRatio W := prod_congr rfl cancel
  rw [eq]

/-- Price the outside forest with all ordinary child factors. -/
theorem evg_outside (D : Data n S) (C : chrClosed n S W)
    (wp : ∀ q ∈ W, 0 ≤ w q) (bp : ∀ q ∈ W, 1 ≤ b q)
    (cancel : ∀ q ∈ W, w q * b q = l^branchCost q * ((q:ℚ)/(q+1)))
    (step : ∀ r ∈ W \ arn_terminals W,
      1 ≤ w r * ∏ q ∈ ordinaryChildren W r, b q) :
    (∏ q ∈ arn_terminals W, w q) ≤ l^(∑ q ∈ W, branchCost q) * arnRatio W := by
  have aux := evg_weight (a := fun _ => 1) D C wp (fun _ _ => zero_le_one) bp cancel
    (fun r h => by rw [one_mul]; exact step r h)
  simpa only [prod_const_one, one_mul] using aux

theorem evg_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) (rate : 1 ≤ l)
    (wp : ∀ q ∈ csmW n S true L, 0 ≤ w q) (bp : ∀ q ∈ csmW n S true L, 1 ≤ b q)
    (cancel : ∀ q ∈ csmW n S true L, w q * b q = l^branchCost q * ((q:ℚ)/(q+1)))
    (step : ∀ r ∈ csmW n S true L \ arn_terminals (csmW n S true L),
      1 ≤ w r * ∏ q ∈ ordinaryChildren (csmW n S true L) r, b q) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    l^21 * (eutTail * cinPair true * (r * ∏ q ∈ arn_terminals (csmW n S true L), w q)) ≤
      l^m * csmU false :=
  eut_outside D large ne miss sel rate
    (evg_outside D (eut_closed D miss sel) wp bp cancel step)

#print axioms evg_step
#print axioms evg_binary
#print axioms evg_outside
#print axioms evg_complete

end FiveSeedForest
