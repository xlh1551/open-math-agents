import CosmosOutside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L : Finset ℕ} {b : Bool}

def csmD (b : Bool) : ℕ := if b then 15 else 10

theorem csm_shift (D : Data n S) (b : Bool) (L : Finset ℕ) :
    2^(∑ q ∈ csmW n S b L, branchCost q) ∣ ∏ q ∈ csmW n S b L, (crdPower n q+1) := by
  rw [←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro q qm
  obtain ⟨po, out, _⟩ := csm_mem qm
  rw [(crl_plain D po out).1]
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl

theorem csm_pair_shift (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    2^(if b then 6 else 0) ∣ ∏ q ∈ clvDrop b, (crdPower n q+1) := by
  unfold clvDrop
  split_ifs with on
  · obtain ⟨_, _, _, x61, x31, _⟩ := ctn_chain D (hb.mp on)
    rw [prod_insert (by decide : 31 ∉ ({61} : Finset ℕ)), prod_singleton, x31, x61]
    decide
  simp

theorem csm_complement (D : Data n S) (roots : csmRoots n S b L) :
    (crdOutside n S \ csmJ n S L).card = 5 + (if b then 4 else 5) := by
  have dis : Disjoint S L := disjoint_left.mpr fun q sm lm => (roots.2 q lm).2.1 sm
  have split : crdOutside n S \ csmJ n S L = S ∪ L := by
    ext q
    constructor
    · intro m
      obtain ⟨qm, miss⟩ := mem_sdiff.mp m
      by_cases sm : q ∈ S
      · exact mem_union.mpr (Or.inl sm)
      exact mem_union.mpr (Or.inr (by
        by_contra lm
        exact miss (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨qm, sm⟩, lm⟩)))
    intro m
    rcases mem_union.mp m with sm|lm
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 sm⟩
    exact mem_sdiff.mpr ⟨(roots.2 _ lm).1, fun h => (mem_sdiff.mp h).2 lm⟩
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  rw [split, card_union_of_disjoint dis, five, roots.1]

/-- The five repeated bases and each chosen root consume a binary place.
When the pair is removed, its own shifts consume six more. -/
theorem csm_budget (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    (∑ q ∈ csmW n S b L, branchCost q) + csmD b ≤
      padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  have sub : csmJ n S L ⊆ crdOutside n S := sdiff_subset.trans sdiff_subset
  have hit : 2^((∑ q ∈ csmW n S b L, branchCost q)+(if b then 6 else 0)) ∣
      ∏ q ∈ csmJ n S L, (crdPower n q+1) := by
    rw [←prod_sdiff (csm_drop D hb roots), pow_add]
    exact mul_dvd_mul (csm_shift D b L) (csm_pair_shift D hb)
  have pay := crl_budget D sub hit
  rw [csm_complement D roots, Nat.add_assoc (∑ q ∈ csmW n S b L, branchCost q)] at pay
  cases b <;> exact pay

#print axioms csm_shift
#print axioms csm_pair_shift
#print axioms csm_complement
#print axioms csm_budget

end FiveSeedForest
