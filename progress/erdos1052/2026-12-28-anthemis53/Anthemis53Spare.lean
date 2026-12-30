import Anthemis53Shift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n F q : ℕ} {S : Finset ℕ} {z : Σ _s : ℕ, ℕ}
    {f : (Σ _s : ℕ, ℕ) → ℕ} {Z : Finset (Σ _s : ℕ, ℕ)}

/-- The test matters only when the entire odd part of the
cyclotomic factor is one odd prime. -/
def antQualifies (S : Finset ℕ) (z : Σ _s : ℕ, ℕ) : Prop :=
  ∀ q : ℕ, ¬2 ∣ q → (acnFactor z = q ∨ acnFactor z = 2*q) → ∀ p ∈ S, ¬p^7 ∣ q+1

theorem ant_single (sq : Squarefree F) (pr : q.Prime) (ne : q ≠ 2)
    (hit : q ∣ F) (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ F → r = q) :
    F = q ∨ F = 2*q := by
  by_cases even : 2 ∣ F
  · exact Or.inr (ang_single sq even pr ne hit only)
  have factors : F.primeFactors = {q} := by
    ext r
    rw [Nat.mem_primeFactors,mem_singleton]
    constructor
    · intro m
      exact only r m.1 (fun eq => even (eq ▸ m.2.1)) m.2.1
    rintro rfl
    exact ⟨pr,hit,sq.ne_zero⟩
  have prod := Nat.prod_primeFactors_of_squarefree sq
  rw [factors,prod_singleton] at prod
  exact Or.inl prod.symm

#print axioms ant_single

/-- Either the factor has another odd prime divisor or its chosen
root must have an ordinary child at least 2^107. -/
theorem ant_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) (pick : angPick n S f)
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
    have upper := ant_shift D large cost at60 many root (qual _ odd eq) miss
    have width := abx_factor D large shape (((trx_complete D large cost).2 at60).1) zm
    omega
  obtain ⟨r,rm,dv⟩ := child
  have miss : r ∉ (acnPairs n S).image f := by
    intro m
    obtain ⟨u,um,same⟩ := mem_image.mp m
    have member : r ∈ adoRoots n S := same ▸ (pick u um).1
    exact ado_no_child D (ang_out D large cost at60 pick zm) member dv
  exact ⟨Sum.inr r,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨rm,miss⟩),dv⟩

#print axioms ant_extra

theorem ant_spare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) (pick : angPick n S f)
    (sub : Z ⊆ acnPairs n S) (qual : ∀ z ∈ Z, antQualifies S z) :
    Z.card ≤ (angSpare n S ((acnPairs n S).image f)).card := by
  choose! g mem rel using fun z (zm : z ∈ Z) =>
    ant_extra D large cost at60 many pick (sub zm) (qual z zm)
  apply card_le_card_of_injOn g
  · exact fun z zm => mem z zm
  intro z zm u um eq
  have first := rel z zm
  rw [eq] at first
  exact ang_separate D large cost at60 pick (sub zm) (sub um) (mem u um) first (rel u um)

#print axioms ant_spare

/-- Each index uses one root and one large prime. Every member of
an arbitrary qualifying subset consumes another place in the two counts. -/
theorem ant_double (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) (sub : Z ⊆ acnPairs n S)
    (qual : ∀ z ∈ Z, antQualifies S z) :
    2*(acnPairs n S).card + Z.card ≤ (adoRoots n S).card + (angHigh n S).card := by
  choose! f mem big hit using fun z (zm : z ∈ acnPairs n S) => abx_supply D large cost at60 zm
  have pick : angPick n S f := fun z zm => ⟨mem z zm, big z zm, hit z zm⟩
  have roots : (acnPairs n S).image f ⊆ adoRoots n S := by
    intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem z zm
  have high : (acnPairs n S).image f ⊆ angHigh n S := by
    intro q qm
    obtain ⟨z,zm,rfl⟩ := mem_image.mp qm
    exact mem_filter.mpr ⟨ang_out D large cost at60 pick zm, (big z zm).le⟩
  have size : ((acnPairs n S).image f).card = (acnPairs n S).card := by
    apply card_image_of_injOn
    intro z zm u um same
    exact ang_distinct D pick zm um same
  have room := ant_spare D large cost at60 many pick sub qual
  rw [angSpare, card_disjSum, card_sdiff_of_subset roots, card_sdiff_of_subset high] at room
  have left := card_le_card roots
  have right := card_le_card high
  omega

#print axioms ant_double

end FiveSeedForest
