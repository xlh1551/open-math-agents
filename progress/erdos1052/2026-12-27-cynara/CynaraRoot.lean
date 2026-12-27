import CymbidiumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q : ℕ} {S L : Finset ℕ} {b : Bool}

def cynPool : Finset ℕ := cypdPool.filter fun p => p < 58000

theorem cyn_pool : (∀ p ∈ cynPool, 1 ≤ p) ∧ (∏ p ∈ cynPool, p) < 2^144 := by
  decide +kernel

def cynH (S : Finset ℕ) (b : Bool) := if b then S.erase 11 else S

theorem cyn_sub (S : Finset ℕ) (b : Bool) : cynH S b ⊆ S := by
  unfold cynH
  split
  · exact erase_subset _ _
  exact Subset.rfl

theorem cyn_card (D : Data n S) (b : Bool) :
    (cynH S b).card = (if b then 4 else 5) := by
  unfold cynH
  rcases D.shape with e|e <;> rw [e] <;> cases b <;> decide

theorem cyn_tall (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sm : s ∈ cynH S b) :
    256 ∣ n.factorization s ∧ 2^1045 ≤ crdPower n s := by
  have mem := cyn_sub S b sm
  by_cases eq : s = 11
  · subst s
    have four : 4 ∣ n.factorization 11 := by
      by_contra miss
      rw [cynH, if_pos (hb.mpr miss)] at sm
      exact notMem_erase _ _ sm
    have dv := cne_bridge D four
    exact ⟨(by decide : 256 ∣ 512).trans dv, (by decide : 2^1045 ≤ 11^512).trans
      (cin_height D mem dv)⟩
  have away : s ∈ S.erase 11 := mem_erase.mpr ⟨eq, mem⟩
  exact ⟨(clv_complete D large).2.2 s away, (by decide : 2^1045 ≤ 17^256).trans
    (csm_height D large away)⟩

/-- If a shift has only one supplier above the cutoff, that supplier
must account for all but at most 145 bits of the shift. -/
theorem cyn_unique (D : Data n S) (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1045 ≤ crdPower n s) (qm : q ∈ crdOutside n S)
    (qh : q ∣ crdPower n s+1)
    (only : ∀ p ∈ crdOutside n S, p ∣ crdPower n s+1 → 58000 ≤ p → p = q) :
    2^900 ≤ crdPower n q := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let I := O.filter fun p => p ∣ F
  let J := I.erase q
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, _, _, eq⟩ := crd_range D
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2 * ∏ p ∈ I, crdPower n p := cypd_strip D sm high (crs_supply O pr div)
  have pool : J ⊆ cynPool := by
    intro p pm
    obtain ⟨ne, pi⟩ := mem_erase.mp pm
    obtain ⟨po, ph⟩ := mem_filter.mp pi
    have small : p < 58000 := lt_of_not_ge fun ge => ne (only p po ph ge)
    exact mem_filter.mpr ⟨cypd_pool D high po ph (small.trans (by decide)), small⟩
  have limit : (∏ p ∈ J, crdPower n p) ≤ 2^144 := calc
    _ = ∏ p ∈ J, p := by
      apply prod_congr rfl
      intro p pm
      obtain ⟨po, ph⟩ := mem_filter.mp (mem_of_mem_erase pm)
      exact (crl_plain D po (fun ps => crs_avoid D high ps ph)).1
    _ ≤ ∏ p ∈ cynPool, p := prod_le_prod_of_subset_of_one_le' pool
      (fun p pm _ => cyn_pool.1 p pm)
    _ ≤ _ := cyn_pool.2.le
  have pos : 0 < ∏ p ∈ I, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have up := Nat.le_of_dvd (Nat.mul_pos Nat.zero_lt_two pos) hit
  rw [←mul_prod_erase I (crdPower n) (mem_filter.mpr ⟨qm, qh⟩)] at up
  by_contra! small
  exact (Nat.lt_succ_of_le height).not_ge
    (up.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul small.le limit)).trans (by decide)))

/-- The chosen roots exhaust the large suppliers if every remaining
ordinary vertex is small. Separation identifies their shifts uniquely. -/
theorem cyn_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : cypdRoots n S b L)
    (small : ∀ p ∈ csmW n S b L, p < 58000) :
    ∀ p ∈ cynH S b ∪ L, 2^900 ≤ crdPower n p := by
  let H := cynH S b
  have sub : H ⊆ S := cyn_sub S b
  have tall (s : ℕ) (sm : s ∈ H) := cyn_tall D large hb sm
  have keep (p : ℕ) (pm : p ∈ crdOutside n S) (out : p ∉ S) (ge : 58000 ≤ p) : p ∈ L := by
    by_contra miss
    have skip : p ∉ clvDrop b := by
      cases b <;> simp [clvDrop]
      omega
    exact ge.not_gt (small p (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pm, out⟩, miss⟩, skip⟩))
  choose! f mem out big hit using fun s (sm : s ∈ H) =>
    cypd_root D (sub sm) (tall s sm).1 (tall s sm).2
  have inj : Set.InjOn f ↑H := by
    intro s sm t tm same
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [same]
    exact hit t tm
  have inc : H.image f ⊆ L := by
    intro q qm
    obtain ⟨s, sm, rfl⟩ := mem_image.mp qm
    exact keep _ (mem s sm) (out s sm) ((by decide : 58000 ≤ 2^18).trans (big s sm))
  have full : H.image f = L := eq_of_subset_of_card_le inc
    (by rw [card_image_of_injOn inj, roots.1.1]; exact (cyn_card D b).ge)
  intro q qm
  rcases mem_union.mp qm with sm|lm
  · exact (by decide : 2^900 ≤ 2^1045).trans (tall q sm).2
  rw [←full] at lm
  obtain ⟨s, sm, rfl⟩ := mem_image.mp lm
  apply cyn_unique D (sub sm) (tall s sm).1 (tall s sm).2 (mem s sm) (hit s sm)
  intro p pm ph ge
  have away : p ∉ S := fun ps => crs_avoid D (tall s sm).1 ps ph
  have im : p ∈ H.image f := full.symm ▸ keep p pm away ge
  obtain ⟨t, tm, rfl⟩ := mem_image.mp im
  exact congrArg f (crs_distinct D (sub tm) (sub sm) pm away (hit t tm) ph)

#print axioms cyn_pool
#print axioms cyn_sub
#print axioms cyn_card
#print axioms cyn_tall
#print axioms cyn_unique
#print axioms cyn_height

end FiveSeedForest
