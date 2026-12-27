import CornflowerComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S : Finset ℕ} {b : Bool}

theorem csm_window (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 9) :
    let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
    32 ≤ m ∧ m ≤ 57 := by
  intro m
  have bounds := crs_limits D (sourceForest n S 2)
  rw [cost] at bounds
  obtain ⟨lo, hi⟩ := crs_price D
  have first : 2^31 < 2^m := lt_of_le_of_lt
    (le_trans (by decide : 2^31 ≤ 11^9) bounds.1) lo
  have last : 2^m < 2^58 := hi.trans_le ((Nat.mul_le_mul_left 2 bounds.2).trans
    (by decide : 2*79^9 ≤ 2^58))
  exact ⟨(Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp first,
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp last)⟩

/-- At most 52 ordinary outside bases and 57 binary places can supply the
shift. Each shift of a high base therefore needs a root of size at least 2^19. -/
theorem csm_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 9)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1045 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^19 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 57 := (csm_window D cost).2
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have away : L ⊆ O \ S := by
    intro p h
    obtain ⟨po, ph⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨po, fun ps => crs_avoid D high ps ph⟩
  have bound : L.card ≤ 52 := by
    have total : O.card ≤ 57 := count.trans cap
    have split : (O \ S).card + S.card = O.card := card_sdiff_add_card_eq_card sub
    exact (card_le_card away).trans (by omega)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^19 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1045 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^19)^52 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^19 := prod_le_prod' small
    _ = (2^19)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

theorem csm_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : s ∈ S.erase 11) : 17^256 ≤ crdPower n s := by
  obtain ⟨ne, mem⟩ := mem_erase.mp sm
  have lo : 17 ≤ s := by
    rcases ctr_cases D mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  exact (Nat.pow_le_pow_left lo 256).trans
    (cin_height D mem ((clv_complete D large).2.2 s sm))

/-- Only these selected roots will be removed. The other outside vertices,
including those above the size threshold, stay in the forest. -/
def csmRoots (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) : Prop :=
  L.card = (if b then 4 else 5) ∧ ∀ q ∈ L,
    q ∈ crdOutside n S ∧ q ∉ S ∧ 2^19 ≤ q ∧ ∃ s ∈ S, q ∣ crdPower n s+1

theorem csm_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    ∃ L, csmRoots n S b L := by
  let H := if b then S.erase 11 else S
  have sub : H ⊆ S := by
    unfold H
    split
    · exact erase_subset _ _
    exact Subset.rfl
  have num : H.card = (if b then 4 else 5) := by
    unfold H
    rcases D.shape with e|e <;> rw [e] <;> cases b <;> decide
  have tall (s : ℕ) (sm : s ∈ H) :
      256 ∣ n.factorization s ∧ 2^1045 ≤ crdPower n s := by
    by_cases eq : s = 11
    · subst s
      have four : 4 ∣ n.factorization 11 := by
        by_contra miss
        rw [show H = S.erase 11 from if_pos (hb.mpr miss)] at sm
        exact notMem_erase _ _ sm
      have dv := cne_bridge D four
      exact ⟨(by decide : 256 ∣ 512).trans dv, (by decide : 2^1045 ≤ 11^512).trans
        (cin_height D (sub sm) dv)⟩
    have mem : s ∈ S.erase 11 := mem_erase.mpr ⟨eq, sub sm⟩
    exact ⟨(clv_complete D large).2.2 s mem, (by decide : 2^1045 ≤ 17^256).trans
      (csm_height D large mem)⟩
  choose! f mem out big hit using fun s (sm : s ∈ H) =>
    csm_root D cost (sub sm) (tall s sm).1 (tall s sm).2
  have inj : Set.InjOn f ↑H := by
    intro s sm t tm same
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [same]
    exact hit t tm
  refine ⟨H.image f, (card_image_of_injOn inj).trans num, ?_⟩
  intro q qm
  obtain ⟨s, sm, rfl⟩ := mem_image.mp qm
  have ge := big s sm
  rw [(crl_plain D (mem s sm) (out s sm)).1] at ge
  exact ⟨mem s sm, out s sm, ge, s, sub sm, hit s sm⟩

#print axioms csm_window
#print axioms csm_root
#print axioms csm_height
#print axioms csm_select

end FiveSeedForest
