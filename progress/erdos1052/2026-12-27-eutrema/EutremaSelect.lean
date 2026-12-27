import EucalyptusComplete
import ErysimumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n k p q : ℕ} {S V R L : Finset ℕ}

def eutTop (V R : Finset ℕ) : Prop :=
  R ⊆ V ∧ ∀ x ∈ V \ R, ∀ y ∈ R, x ≤ y

theorem eut_extend (top : eutTop V R) (small : R.card < V.card) :
    ∃ x ∈ V \ R, eutTop V (insert x R) := by
  have card := card_sdiff_add_card_eq_card top.1
  obtain ⟨x, xm, max⟩ := (V \ R).exists_max_image id (card_pos.mp (by omega))
  refine ⟨x, xm, insert_subset (mem_sdiff.mp xm).1 top.1, ?_⟩
  intro z zm y ym
  have left : z ∈ V \ R := mem_sdiff.mpr
    ⟨(mem_sdiff.mp zm).1, fun h => (mem_sdiff.mp zm).2 (mem_insert_of_mem h)⟩
  rcases mem_insert.mp ym with rfl|h
  · exact max z left
  exact top.2 z left y h

theorem eut_top (le : k ≤ V.card) : ∃ R, eutTop V R ∧ R.card = k := by
  induction k with
  | zero => exact ⟨∅, ⟨empty_subset _, fun _ _ _ h => (notMem_empty _ h).elim⟩, card_empty⟩
  | succ k ih =>
    obtain ⟨R, top, size⟩ := ih (by omega)
    obtain ⟨x, xm, ext⟩ := eut_extend top (by omega)
    exact ⟨insert x R, ext, by rw [card_insert_of_notMem (mem_sdiff.mp xm).2, size]⟩

theorem eut_high (top : eutTop V R)
    (size : R.card ≤ (V.filter fun x => k ≤ x).card) :
    R ⊆ V.filter fun x => k ≤ x := by
  intro y ym
  refine mem_filter.mpr ⟨top.1 ym, ?_⟩
  by_contra bad
  have sub : (V.filter fun x => k ≤ x) ⊆ R.erase y := by
    intro z zm
    obtain ⟨zv, hi⟩ := mem_filter.mp zm
    refine mem_erase.mpr ⟨by omega, ?_⟩
    by_contra out
    exact bad (hi.trans (top.2 z (mem_sdiff.mpr ⟨zv, out⟩) y ym))
  have tiny := size.trans (card_le_card sub)
  have eq := card_erase_add_one ym
  omega

def eutChosen (n : ℕ) (S L : Finset ℕ) : Prop :=
  eutTop (crdOutside n S \ S) L ∧ L.card = 10 ∧ L ⊆ eucBig n S 21 ∧
    ∃ x ∈ L, L.erase x ⊆ eucBig n S 40

/-- Remove the largest ten ordinary primes outside the binary forest.
The order of the cut ensures closure even for vertices with several children. -/
theorem eut_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22) :
    ∃ L, eutChosen n S L := by
  let V := crdOutside n S \ S
  have ten := euc_complete D large shape cost
  have nine := euc_nine D large shape cost
  have room : 10 ≤ V.card := ten.trans (card_le_card (filter_subset _ _))
  obtain ⟨R, top, size⟩ := eut_top (V := V) (k := 9) (by omega)
  obtain ⟨x, xm, more⟩ := eut_extend top (by omega)
  have ne := (mem_sdiff.mp xm).2
  have card : (insert x R).card = 10 := by rw [card_insert_of_notMem ne, size]
  refine ⟨insert x R, more, card, eut_high more (card.le.trans ten), x, mem_insert_self .., ?_⟩
  rw [erase_insert ne]
  exact eut_high top (size.le.trans nine)

theorem eut_drop (D : Data n S) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) : clvDrop true ⊆ csmJ n S L := by
  obtain ⟨_, mid, last, _⟩ := ctn_chain D miss
  have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have no31 : 31 ∉ L := fun m => (by decide : ¬2^21 ≤ 31) (mem_filter.mp (sel.2.2.1 m)).2
  have no61 : 61 ∉ L := fun m => (by decide : ¬2^21 ≤ 61) (mem_filter.mp (sel.2.2.1 m)).2
  exact insert_subset (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨last, out.1⟩, no31⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mid, out.2⟩, no61⟩))

theorem eut_closed (D : Data n S) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) : chrClosed n S (csmW n S true L) := by
  refine ⟨csm_sub D true L, ?_⟩
  intro r rm p pm dv
  obtain ⟨ro, out, away, skip⟩ := csm_mem rm
  obtain ⟨pn, ne, ps⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n r+1 := by rwa [(crl_plain D ro out).1]
  have po := ctn_force D pr ne ro hit
  have free : r ∈ clvV n S true := mem_sdiff.mpr ⟨csm_sub D true L rm, skip⟩
  have avoid := (mem_sdiff.mp ((elc_closed D miss).2 r free p pm dv)).2
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, ps⟩, ?_⟩, avoid⟩
  intro pl
  have le := sel.1.2 r (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ro, out⟩, away⟩) p pl
  have rp := (crl_plain D ro out).2.2
  have odd := (ced_spec D pm).2
  have pair : 2*p ∣ r+1 :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
      (by omega) dv
  have hi := Nat.le_of_dvd (Nat.succ_pos _) pair
  have lo := pr.two_le
  omega

#print axioms eut_extend
#print axioms eut_top
#print axioms eut_high
#print axioms eut_select
#print axioms eut_drop
#print axioms eut_closed

end FiveSeedForest
