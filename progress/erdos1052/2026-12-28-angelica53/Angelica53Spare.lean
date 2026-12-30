import Angelica53Child

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s : ℕ} {S : Finset ℕ} {z u : Σ _s : ℕ, ℕ}
    {f : (Σ _s : ℕ, ℕ) → ℕ} {w : ℕ ⊕ ℕ}

/-- One large root for every cyclotomic index. -/
def angPick (n : ℕ) (S : Finset ℕ) (f : (Σ _s : ℕ, ℕ) → ℕ) : Prop :=
  ∀ z ∈ acnPairs n S, f z ∈ adoRoots n S ∧ 2^107 < f z ∧ f z ∣ acnFactor z

theorem ang_distinct (D : Data n S) (pick : angPick n S f)
    (zm : z ∈ acnPairs n S) (um : u ∈ acnPairs n S) (same : f z = f u) :
    z = u := by
  have hit := (pick z zm).2.2
  rw [same] at hit
  exact acn_unique D (mem_filter.mp (pick u um).1).1 zm um hit (pick u um).2.2

#print axioms ang_distinct

theorem ang_out (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pick : angPick n S f) (zm : z ∈ acnPairs n S) :
    f z ∈ kdnOutside n S false :=
  (mem_sdiff.mp (ado_root_mem D large cost at60 (pick z zm).1).1).1

#print axioms ang_out

/-- The two counts each have their own copy of the selected roots.
Keep the remaining roots and the remaining large ordinary primes
in separate summands. -/
noncomputable def angSpare (n : ℕ) (S I : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  (adoRoots n S \ I).disjSum (angHigh n S \ I)

/-- A witness in the first summand is a second root of the factor.
In the second summand it is a child of the selected root q. -/
def angWitness (z : Σ _s : ℕ, ℕ) (q : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl r => r ∣ acnFactor z
  | .inr r => r ∣ q+1

theorem ang_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pick : angPick n S f) (sm : s ∈ angBases) :
    ∃ w ∈ angSpare n S ((acnPairs n S).image f),
      angWitness (angDyad n s) (f (angDyad n s)) w := by
  have shape := (scl_equality D large cost).1
  let z := angDyad n s
  obtain ⟨zm,value⟩ := ang_dyad D shape sm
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
  have even : 2 ∣ acnFactor z := by
    change 2 ∣ acnFactor (angDyad n s)
    rw [value]
    have odd : s^(2^(padicValNat 2 (n.factorization s)))%2 = 1 := by
      rw [Nat.pow_mod, (ang_bases s sm).2.2.1, one_pow]
      decide
    omega
  obtain ⟨po,away⟩ := mem_sdiff.mp (mem_filter.mp root).1
  have pr := (crl_plain D po away).2.1
  have eq := ang_single (abx_squarefree D large shape zm) even pr (by omega) hit only
  have qm := ang_out D large cost at60 pick zm
  obtain ⟨lo,hi⟩ := ang_levels D large cost at60 sm
  obtain ⟨r,rm,dv⟩ := ang_child D large cost at60 qm sm lo hi (value.symm.trans eq)
  have miss : r ∉ (acnPairs n S).image f := by
    intro m
    obtain ⟨u,um,same⟩ := mem_image.mp m
    have member : r ∈ adoRoots n S := same ▸ (pick u um).1
    exact ado_no_child D qm member dv
  exact ⟨Sum.inr r,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨rm,miss⟩),dv⟩

#print axioms ang_extra

/-- A shared extra root determines the index by squarefreeness.
A shared ordinary child determines the parent, hence the index. -/
theorem ang_separate (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pick : angPick n S f) (zm : z ∈ acnPairs n S) (um : u ∈ acnPairs n S)
    (wm : w ∈ angSpare n S ((acnPairs n S).image f))
    (first : angWitness z (f z) w) (second : angWitness u (f u) w) : z = u := by
  cases w with
  | inl r =>
    have rm : r ∈ adoRoots n S := (mem_sdiff.mp (inl_mem_disjSum.mp wm)).1
    exact acn_unique D (mem_filter.mp rm).1 zm um first second
  | inr r =>
    have rm : r ∈ angHigh n S := (mem_sdiff.mp (inr_mem_disjSum.mp wm)).1
    have same := lvd_unique D (ang_out D large cost at60 pick zm)
      (ang_out D large cost at60 pick um) (mem_filter.mp rm).1 first second
    exact ang_distinct D pick zm um same

#print axioms ang_separate

theorem ang_spare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pick : angPick n S f) :
    4 ≤ (angSpare n S ((acnPairs n S).image f)).card := by
  have shape := (scl_equality D large cost).1
  choose! g mem rel using fun s (sm : s ∈ angBases) => ang_extra D large cost at60 pick sm
  rw [←show angBases.card = 4 by decide]
  apply card_le_card_of_injOn g
  · exact fun s sm => mem s sm
  intro s sm t tm eq
  have first := rel s sm
  rw [eq] at first
  have same := ang_separate D large cost at60 pick (ang_dyad D shape sm).1
    (ang_dyad D shape tm).1 (mem t tm) first (rel t tm)
  exact congrArg Sigma.fst same

#print axioms ang_spare

end FiveSeedForest
