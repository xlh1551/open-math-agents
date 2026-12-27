import Hebe41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n k h : ℕ} {S L : Finset ℕ}

/-- Remove the largest k ordinary outside primes, all at least 2^h.
No prime is removed on the basis of its shift alone. -/
def hthChosen (n : ℕ) (S : Finset ℕ) (k h : ℕ) (L : Finset ℕ) : Prop :=
  eutTop (crdOutside n S \ S) L ∧ L.card = k ∧ L ⊆ eucBig n S h

theorem hth_select (many : k ≤ (eucBig n S h).card) :
    ∃ L, hthChosen n S k h L := by
  have room : k ≤ (crdOutside n S \ S).card :=
    many.trans (card_le_card (filter_subset _ _))
  obtain ⟨L, top, size⟩ := eut_top room
  exact ⟨L, top, size, eut_high top (size.le.trans many)⟩

theorem hth_set (n : ℕ) (S L : Finset ℕ) :
    csmW n S false L = (crdOutside n S \ S) \ L := by
  simp [csmW, clvDrop, csmJ]

theorem hth_closed (D : Data n S) (sel : hthChosen n S k h L) :
    chrClosed n S (csmW n S false L) := by
  refine ⟨csm_sub D false L, ?_⟩
  intro r rm p pm dv
  obtain ⟨ro, out, _, _⟩ := csm_mem rm
  obtain ⟨pn, ne, ps⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n r+1 := by rwa [(crl_plain D ro out).1]
  have po := ctn_force D pr ne ro hit
  rw [hth_set] at rm ⊢
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, ps⟩, ?_⟩
  intro pl
  have le := sel.1.2 r rm p pl
  have rp := (crl_plain D ro out).2.2
  have odd := (ced_spec D pm).2
  have pair : 2*p ∣ r+1 :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
      (by omega) dv
  have hi := Nat.le_of_dvd (Nat.succ_pos _) pair
  have lo := pr.two_le
  omega

/-- The removed large primes and all repeated bases are still present
in the complementary budget, regardless of which forest contains 31. -/
theorem hth_budget (D : Data n S) (sel : hthChosen n S k h L) :
    (∑ q ∈ csmW n S false L, branchCost q) + (5+k) ≤
      padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  have sub : csmW n S false L ⊆ crdOutside n S := fun _ m => (csm_mem m).1
  have pay := crl_budget D sub (csm_shift D false L)
  have dis : Disjoint S L := disjoint_left.mpr fun _ sm lm => (mem_sdiff.mp (sel.1.1 lm)).2 sm
  have inside : S ∪ L ⊆ crdOutside n S \ csmW n S false L := by
    intro p m
    rcases mem_union.mp m with sm|lm
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun w => (csm_mem w).2.1 sm⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (sel.1.1 lm)).1, fun w => (csm_mem w).2.2.1 lm⟩
  have count := card_le_card inside
  rw [card_union_of_disjoint dis, show S.card = 5 by rcases D.shape with e|e <;> rw [e] <;> decide,
    sel.2.1] at count
  exact (Nat.add_le_add_left count _).trans pay

#print axioms hth_select
#print axioms hth_set
#print axioms hth_closed
#print axioms hth_budget

end FiveSeedForest
