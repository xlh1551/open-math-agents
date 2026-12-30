import Adonis53Smooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

noncomputable def adoRoots (n : ℕ) (S : Finset ℕ) :=
  (crdOutside n S \ S).filter (yrrRoot n S)

noncomputable def adoPrefix (n : ℕ) (S : Finset ℕ) :=
  nrxPrefix (kdnOutside n S false) 58000

noncomputable def adoRest (n : ℕ) (S : Finset ℕ) :=
  kdnOutside n S false \ adoPrefix n S

variable {n p q b : ℕ} {S : Finset ℕ}

theorem ado_outside (n : ℕ) (S : Finset ℕ) :
    kdnOutside n S false = crdOutside n S \ S := by simp [kdnOutside, clvDrop]

theorem ado_root_mem (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S) : q ∈ adoRest n S ∧ 2^24 < q := by
  obtain ⟨m, hit⟩ := mem_filter.mp qm
  have big := ywx_complete D large cost at60 m hit
  have inside : q ∈ kdnOutside n S false := by rwa [ado_outside]
  exact ⟨mem_sdiff.mpr ⟨inside, fun h =>
    (mem_filter.mp h).2.not_ge ((by decide : 58000 ≤ 2^24).trans big.le)⟩, big⟩

/-- A root has already been supplied by a repeated base. Allowing it
to divide another shifted power would count it twice. -/
theorem ado_no_child (D : Data n S) (pm : p ∈ kdnOutside n S false)
    (qm : q ∈ adoRoots n S) (dv : q ∣ p+1) : False := by
  obtain ⟨po, away⟩ := mem_sdiff.mp (mem_sdiff.mp pm).1
  obtain ⟨m, s, sm, hit⟩ := mem_filter.mp qm
  obtain ⟨qo, out⟩ := mem_sdiff.mp m
  obtain ⟨_, pr, rem⟩ := crl_plain D qo out
  have ne : p ≠ s := fun e => away (e.symm ▸ sm)
  have first : q ∣ crdPower n p+1 := by rwa [(crl_plain D po away).1]
  exact separated D (mem_sdiff.mp po).1 (mem_sdiff.mp (crd_cover D sm)).1 ne pr
    (by omega) out (by rwa [Nat.add_comm 1]) (by rwa [Nat.add_comm 1])

/-- If no remaining nonroot divides the shift, the small catalogue
and the five repeated primes suffice. Only repeated primes can occur twice. -/
theorem ado_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ kdnOutside n S false) (eq : p+1 = 2*b) (odd : ¬2 ∣ b)
    (free : ∀ q ∈ adoRest n S, q ∉ adoRoots n S → ¬q ∣ p+1) :
    oxsCover b adoSupport := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have db : b ∣ p+1 := by rw [eq]; exact dvd_mul_left _ _
  intro q pr dv
  by_cases sm : q ∈ S
  · obtain ⟨listed, rep⟩ := ado_listed.1 q (shape ▸ sm)
    exact ⟨listed, fun _ => rep⟩
  have ne : q ≠ 2 := fun e => odd (e ▸ dv)
  have hit := dv.trans db
  have member := (lvd_child D ha hb pm pr ne sm hit).1
  have early : q ∈ adoPrefix n S := by
    by_contra miss
    exact free q (mem_sdiff.mpr ⟨member, miss⟩) (fun root => ado_no_child D pm root hit) hit
  refine ⟨?_, fun sq => (lvd_once D ha hb pm member (sq.trans db)).elim⟩
  by_cases base : q ∈ trfBase
  · exact ado_listed.2.1 q base
  obtain ⟨C, row, _⟩ :=
    (zzp_catalogue D large cost at60).2 q (mem_sdiff.mpr ⟨early,base⟩)
  exact ado_listed.2.2 _ row

theorem ado_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ adoRoots n S)
    (free : ∀ p ∈ adoRest n S, p ∉ adoRoots n S → ¬p ∣ q+1) :
    2^27 < q := by
  obtain ⟨m, lo⟩ := ado_root_mem D large cost at60 qm
  obtain ⟨member, hit⟩ := mem_filter.mp qm
  obtain ⟨qo, out⟩ := mem_sdiff.mp member
  have stride := (yrr_root D large (scl_equality D large cost).1
    (((trx_complete D large cost).2 at60).1) member hit).1
  have eq : q+1 = 2*((q+1)/2) := by omega
  have cover := ado_cover D large cost at60 (mem_sdiff.mp m).1 eq (by omega) free
  exact ado_smooth (crl_plain D qo out).2.1 lo eq (by omega) cover

/-- A single ordinary nonroot can be used by at most one root. Thus
at least twenty of the twenty-one roots have the stronger lower bound. -/
theorem ado_far (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (num : (adoRoots n S).card = 21) (rest : adoRest n S = insert p (adoRoots n S)) :
    19 < ((adoRoots n S).filter fun q => 2^27 ≤ q).card := by
  have pm : p ∈ adoRest n S := by rw [rest]; exact mem_insert_self _ _
  have high (q : ℕ) (qm : q ∈ adoRoots n S) (miss : ¬p ∣ q+1) : 2^27 ≤ q := by
    apply (ado_high D large cost at60 qm ?_).le
    intro s sm out
    rw [rest] at sm
    rwa [(mem_insert.mp sm).resolve_right out]
  by_cases used : ∃ r ∈ adoRoots n S, p ∣ r+1
  · obtain ⟨r, rm, hit⟩ := used
    have size := card_erase_add_one rm
    have enough : 19 < ((adoRoots n S).erase r).card := by omega
    apply enough.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨ne, m⟩ := mem_erase.mp qm
    have here := (mem_sdiff.mp (ado_root_mem D large cost at60 m).1).1
    have there := (mem_sdiff.mp (ado_root_mem D large cost at60 rm).1).1
    exact mem_filter.mpr ⟨m, high q m fun dv =>
      ne (lvd_unique D here there (mem_sdiff.mp pm).1 dv hit)⟩
  apply (show 19 < (adoRoots n S).card by omega).trans_le
  apply card_le_card
  exact fun q qm => mem_filter.mpr ⟨qm, high q qm fun dv => used ⟨q,qm,dv⟩⟩

#print axioms ado_outside
#print axioms ado_root_mem
#print axioms ado_no_child
#print axioms ado_cover
#print axioms ado_high
#print axioms ado_far

end FiveSeedForest
