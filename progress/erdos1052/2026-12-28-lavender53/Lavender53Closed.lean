import Kerria53Gap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q r : ℕ} {S L X : Finset ℕ} {b : Bool}

theorem lvd_split (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :
    csmW n S b L = kdnOutside n S b \ L := by
  ext p
  simp only [csmW, csmJ, kdnOutside, mem_sdiff]
  tauto

theorem lvd_all (n : ℕ) (S : Finset ℕ) (b : Bool) :
    csmW n S b ∅ = kdnOutside n S b := by rw [lvd_split, sdiff_empty]

theorem lvd_sub (D : Data n S) (b : Bool) :
    kdnOutside n S b ⊆ (ordinary n S).erase 3 := by
  rw [←lvd_all]
  exact csm_sub D b ∅

theorem lvd_disjoint (n : ℕ) (S : Finset ℕ) (b : Bool) :
    Disjoint (anchorForest n S) (kdnOutside n S b) := by
  rw [←lvd_all]
  exact csm_disjoint n S b ∅

/-- Use the initial segment below p in the Kerria child lemma. This gives
closure for every p without imposing an upper bound on the odd cost. -/
theorem lvd_child (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (pm : p ∈ kdnOutside n S b)
    (pr : q.Prime) (ne : q ≠ 2) (out : q ∉ S) (dv : q ∣ p+1) :
    q ∈ kdnOutside n S b ∧ q < p := by
  let X := (kdnOutside n S b).filter fun z => z < p
  have mem : p ∈ kdnOutside n S b \ X :=
    mem_sdiff.mpr ⟨pm, fun h => (lt_irrefl p) (mem_filter.mp h).2⟩
  have least : ∀ z ∈ kdnOutside n S b \ X, p ≤ z := by
    intro z zm
    obtain ⟨m, miss⟩ := mem_sdiff.mp zm
    exact le_of_not_gt fun h => miss (mem_filter.mpr ⟨m, h⟩)
  obtain ⟨qm, lt⟩ := kdn_child D ha hb mem least pr ne out dv
  exact ⟨(mem_filter.mp qm).1, lt⟩

theorem lvd_closed (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    chrClosed n S (kdnOutside n S b) := by
  refine ⟨lvd_sub D b, ?_⟩
  intro p pm q qm dv
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase qm)
  exact (lvd_child D ha hb pm (Nat.prime_of_mem_primeFactors pn) ne out dv).1

/-- Ordinary children occur without multiplicity. -/
theorem lvd_once (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (pm : p ∈ kdnOutside n S b)
    (qm : q ∈ kdnOutside n S b) : ¬q^2 ∣ p+1 :=
  clv_once D (lvd_closed D ha hb) pm qm

/-- The shift of a later parent cannot reuse a consumed ordinary child. -/
theorem lvd_unique (D : Data n S) (pm : p ∈ kdnOutside n S b)
    (rm : r ∈ kdnOutside n S b) (qm : q ∈ kdnOutside n S b)
    (dp : q ∣ p+1) (dr : q ∣ r+1) : p = r := by
  have sub := lvd_sub D b
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase (sub qm))
  have po := mem_of_mem_erase (sub pm)
  have ro := mem_of_mem_erase (sub rm)
  by_contra diff
  exact separated D (mem_filter.mp po).1 (mem_filter.mp ro).1 diff
    (Nat.prime_of_mem_primeFactors pn) ne out (arn_shifted_dvd D po dp) (arn_shifted_dvd D ro dr)

/-- Any initial segment is closed. The two uses are an absolute cutoff
in the ordered search and the complement of a top selection for pricing. -/
theorem lvd_initial (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (lower : ∀ p ∈ X, ∀ q ∈ kdnOutside n S b, q < p → q ∈ X) :
    chrClosed n S X := by
  refine ⟨sub.trans (lvd_sub D b), ?_⟩
  intro p pm q qm dv
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase qm)
  obtain ⟨m, lt⟩ := lvd_child D ha hb (sub pm) (Nat.prime_of_mem_primeFactors pn) ne out dv
  exact lower p pm q m lt

theorem lvd_prefix (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (t : ℕ) :
    chrClosed n S ((kdnOutside n S b).filter fun p => p < t) := by
  apply lvd_initial D ha hb (filter_subset _ _)
  exact fun _ pm _ qm lt => mem_filter.mpr ⟨qm, lt.trans (mem_filter.mp pm).2⟩

theorem lvd_top (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sel : eutTop (crdOutside n S \ S) L) :
    chrClosed n S (csmW n S b L) := by
  rw [lvd_split]
  apply lvd_initial D ha hb sdiff_subset
  intro p pm q qm lt
  have here : p ∈ (crdOutside n S \ S) \ L :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp pm).1).1, (mem_sdiff.mp pm).2⟩
  exact mem_sdiff.mpr ⟨qm, fun hit => lt.not_ge (sel.2 p here q hit)⟩

#print axioms lvd_split
#print axioms lvd_all
#print axioms lvd_sub
#print axioms lvd_disjoint
#print axioms lvd_child
#print axioms lvd_closed
#print axioms lvd_once
#print axioms lvd_unique
#print axioms lvd_initial
#print axioms lvd_prefix
#print axioms lvd_top

end FiveSeedForest
