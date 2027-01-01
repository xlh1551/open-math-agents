import Bluebell53Shift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ} {z : Σ _s : ℕ, ℕ}
    {f : (Σ _s : ℕ, ℕ) → ℕ} {Z : Finset (Σ _s : ℕ, ℕ)}

/-- A qualifying index supplies an unselected root or a large ordinary child. -/
theorem blb_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 11 ≤ (acnPairs n S).card) (pick : angPick n S f)
    (zm : z ∈ acnPairs n S) (qual : antQualifies S z) :
    ∃ w ∈ angSpare n S ((acnPairs n S).image f), angWitness z (f z) w := by
  have shape := (scl_equality D large cost).1
  obtain ⟨root,big,hit⟩ := pick z zm
  by_cases alt : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ acnFactor z ∧ r ≠ f z
  · obtain ⟨r,pr,ne,dv,diff⟩ := alt
    have member := abx_root D large shape zm pr ne dv
    have miss : r ∉ (acnPairs n S).image f := by
      intro m
      obtain ⟨u,um,same⟩ := mem_image.mp m
      have hu := (pick u um).2.2
      rw [same] at hu
      have equal : u = z := acn_unique D (mem_filter.mp member).1 um zm hu dv
      exact diff (same.symm.trans (congrArg f equal))
    exact ⟨Sum.inl r,inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨member,miss⟩),dv⟩
  have only (r : ℕ) (pr : r.Prime) (ne : r ≠ 2) (dv : r ∣ acnFactor z) : r = f z :=
    Classical.byContradiction fun diff => alt ⟨r,pr,ne,dv,diff⟩
  obtain ⟨po,away⟩ := mem_sdiff.mp (mem_filter.mp root).1
  have pr := (crl_plain D po away).2.1
  have ne : f z ≠ 2 := by omega
  have eq := ant_single (abx_squarefree D large shape zm) pr ne hit only
  have odd : ¬2 ∣ f z := fun dv => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm
  have child : ∃ r ∈ angHigh n S, r ∣ f z+1 := by
    by_contra! miss
    have upper := blb_shift D large cost at60 many root (qual _ odd eq) miss
    have width := abx_factor D large shape (((trx_complete D large cost).2 at60).1) zm
    have cap : 2 * (2:ℕ)^2034 ≤ 2^2048 := by decide
    omega
  obtain ⟨r,rm,dv⟩ := child
  have miss : r ∉ (acnPairs n S).image f := by
    intro m
    obtain ⟨u,um,same⟩ := mem_image.mp m
    have member : r ∈ adoRoots n S := same ▸ (pick u um).1
    exact ado_no_child D (ang_out D large cost at60 pick zm) member dv
  exact ⟨Sum.inr r,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨rm,miss⟩),dv⟩

#print axioms blb_extra

/-- Count the witnesses in the disjoint parts of the union. -/
theorem blb_spare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 11 ≤ (acnPairs n S).card) (pick : angPick n S f)
    (sub : Z ⊆ acnPairs n S) (qual : ∀ z ∈ Z, antQualifies S z) :
    Z.card ≤ ((adoRoots n S \ (acnPairs n S).image f).disjSum
      (angHigh n S \ adoRoots n S)).card := by
  choose! g mem rel using fun z (zm : z ∈ Z) =>
    blb_extra D large cost at60 many pick (sub zm) (qual z zm)
  apply card_le_card_of_injOn g
  · intro z zm
    have wm := mem z zm
    have relz := rel z zm
    cases eq : g z with
    | inl r =>
      rw [eq] at wm
      exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp wm)
    | inr r =>
      rw [eq] at wm relz
      have high := (mem_sdiff.mp (inr_mem_disjSum.mp wm)).1
      have away : r ∉ adoRoots n S := fun root =>
        ado_no_child D (ang_out D large cost at60 pick (sub zm)) root relz
      exact inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨high,away⟩)
  intro z zm u um eq
  have first := rel z zm
  rw [eq] at first
  exact ang_separate D large cost at60 pick (sub zm) (sub um) (mem u um) first (rel u um)

#print axioms blb_spare

/-- The chosen large roots give an image of the same cardinality as the indices. -/
theorem blb_selected (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pick : angPick n S f) :
    (acnPairs n S).image f ⊆ angHigh n S ∧
      ((acnPairs n S).image f).card = (acnPairs n S).card := by
  constructor
  · intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem_filter.mpr ⟨ang_out D large cost at60 pick zm, (pick z zm).2.1.le⟩
  apply card_image_of_injOn
  intro z zm u um same
  exact ang_distinct D pick zm um same

#print axioms blb_selected

theorem blb_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (acnPairs n S).card ≤ (angHigh n S).card := by
  choose! f mem big hit using fun z (zm : z ∈ acnPairs n S) => abx_supply D large cost at60 zm
  have pick : angPick n S f := fun z zm => ⟨mem z zm, big z zm, hit z zm⟩
  obtain ⟨high,size⟩ := blb_selected D large cost at60 pick
  rw [←size]
  exact card_le_card high

#print axioms blb_high

/-- Each index uses one selected root, and each qualifying index
uses a distinct additional prime from the union. -/
theorem blb_union (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 11 ≤ (acnPairs n S).card) (sub : Z ⊆ acnPairs n S)
    (qual : ∀ z ∈ Z, antQualifies S z) :
    (acnPairs n S).card + Z.card ≤ (angHigh n S ∪ adoRoots n S).card ∧
      2*(acnPairs n S).card + Z.card ≤ (adoRoots n S).card + (angHigh n S).card := by
  choose! f mem big hit using fun z (zm : z ∈ acnPairs n S) => abx_supply D large cost at60 zm
  have pick : angPick n S f := fun z zm => ⟨mem z zm, big z zm, hit z zm⟩
  have roots : (acnPairs n S).image f ⊆ adoRoots n S := by
    intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem z zm
  obtain ⟨high,size⟩ := blb_selected D large cost at60 pick
  have room := blb_spare D large cost at60 many pick sub qual
  rw [card_disjSum] at room
  have pay := card_sdiff_add_card_eq_card roots
  have rest := card_sdiff_add_card (angHigh n S) (adoRoots n S)
  have both := card_le_card (subset_inter high roots)
  have count := card_union_add_card_inter (angHigh n S) (adoRoots n S)
  omega

#print axioms blb_union

end FiveSeedForest
