import CosmosRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S L : Finset ℕ} {b : Bool}

noncomputable def csmJ (n : ℕ) (S L : Finset ℕ) :=
  (crdOutside n S \ S) \ L

noncomputable def csmW (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :=
  csmJ n S L \ clvDrop b

theorem csm_mem (h : q ∈ csmW n S b L) :
    q ∈ crdOutside n S ∧ q ∉ S ∧ q ∉ L ∧ q ∉ clvDrop b := by
  obtain ⟨qm, pair⟩ := mem_sdiff.mp h
  obtain ⟨m, away⟩ := mem_sdiff.mp qm
  exact ⟨(mem_sdiff.mp m).1, (mem_sdiff.mp m).2, away, pair⟩

theorem csm_disjoint (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :
    Disjoint (anchorForest n S) (csmW n S b L) := by
  apply disjoint_left.mpr
  intro q qm h
  exact (mem_sdiff.mp (csm_mem h).1).2 (mem_insert_of_mem (mem_of_mem_erase qm))

theorem csm_sub (D : Data n S) (b : Bool) (L : Finset ℕ) :
    csmW n S b L ⊆ (ordinary n S).erase 3 := by
  intro q h
  obtain ⟨qm, out, _⟩ := csm_mem h
  have res := (crl_plain D qm out).2.2
  exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(mem_sdiff.mp qm).1, by omega, out⟩⟩

theorem csm_drop (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) : clvDrop b ⊆ csmJ n S L := by
  unfold clvDrop
  split_ifs with on
  · obtain ⟨_, mid, last, _⟩ := ctn_chain D (hb.mp on)
    have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have no31 : 31 ∉ L := fun m => (by decide : ¬2^19 ≤ 31) (roots.2 _ m).2.2.1
    have no61 : 61 ∉ L := fun m => (by decide : ¬2^19 ≤ 61) (roots.2 _ m).2.2.1
    exact insert_subset (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨last, out.1⟩, no31⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mid, out.2⟩, no61⟩))
  exact empty_subset _

/-- The separated-shift condition prevents any retained ordinary parent
from using a selected root. It also excludes the two removed suppliers
in the case where the exponent at 11 is twice an odd number. -/
theorem csm_closed (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) : chrClosed n S (csmW n S b L) := by
  refine ⟨csm_sub D b L, ?_⟩
  intro q h p pm dv
  obtain ⟨qm, out, _, skip⟩ := csm_mem h
  obtain ⟨pn, ne, away⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n q+1 := by rwa [(crl_plain D qm out).1]
  have po := ctn_force D pr ne qm hit
  have unique (s : ℕ) (sm : s ∈ crdOutside n S) (second : p ∣ crdPower n s+1) : q = s := by
    by_contra diff
    apply separated D (mem_sdiff.mp qm).1 (mem_sdiff.mp sm).1 diff pr ne away
    · rwa [Nat.add_comm 1]
    rwa [Nat.add_comm 1]
  have avoid (s : ℕ) (sm : s ∈ S) (second : p ∣ crdPower n s+1) : False :=
    out ((unique s (crd_cover D sm) second).symm ▸ sm)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, ?_⟩, ?_⟩
  · intro m
    obtain ⟨s, sm, second⟩ := (roots.2 p m).2.2.2
    exact avoid s sm second
  unfold clvDrop at skip ⊢
  split_ifs with on
  · have bad := hb.mp on
    obtain ⟨_, mid, _, x61, _⟩ := ctn_chain D bad
    intro m
    rcases mem_insert.mp m with eq|last
    · have step : p ∣ crdPower n 61+1 := by rw [eq, x61]; decide
      rw [if_pos on] at skip
      exact skip (mem_insert_of_mem (mem_singleton.mpr (unique 61 mid step)))
    have eq : p = 61 := mem_singleton.mp last
    have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    apply avoid 11 sm
    rw [eq]
    by_contra miss
    exact bad (cst_lift (cst_even D sm) (by decide : 61 ∣ 11^2+1) miss)
  exact notMem_empty _

theorem csm_omit31 (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (on : b = true) (L : Finset ℕ) : 31 ∉ anchorForest n S ∪ csmW n S b L := by
  intro h
  rcases mem_union.mp h with left|right
  · have out := (ctn_chain D (hb.mp on)).2.2.1
    exact (mem_sdiff.mp out).2 (mem_insert_of_mem (mem_of_mem_erase left))
  exact (csm_mem right).2.2.2 (by rw [on]; decide)

#print axioms csm_mem
#print axioms csm_disjoint
#print axioms csm_sub
#print axioms csm_drop
#print axioms csm_closed
#print axioms csm_omit31

end FiveSeedForest
