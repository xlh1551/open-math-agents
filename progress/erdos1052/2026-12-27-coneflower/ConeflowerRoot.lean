import ConeflowerStrict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S J : Finset ℕ}

theorem cnf_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 8) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 51 := by
  let T := sourceForest n S 2
  let m := padicValNat 2 n + 1 - charge T 2
  have lim := (crs_limits D (sourceForest n S 2)).2
  have bound := lim.trans (Nat.pow_le_pow_right (by decide : 0 < 79) cost)
  have lt : 2 * 2^m < 2 * 2^52 :=
    (chv_lower D).trans_le ((Nat.mul_le_mul_left 3 bound).trans (by decide : 3 * 79^8 ≤ 2 * 2^52))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (Nat.lt_of_mul_lt_mul_left lt))

-- At costs through eight there are at most 46 outside primes other than the repeated
-- bases. A shift of height at least 2^1025 cannot be supplied below 2^21.
theorem cnf_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1025 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^21 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 51 := cnf_cap D cost
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have away : L ⊆ O \ S := by
    intro p h
    obtain ⟨po, ph⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨po, fun ps => crs_avoid D high ps ph⟩
  have bound : L.card ≤ 46 := by
    have total : O.card ≤ 51 := count.trans cap
    have split : (O \ S).card + S.card = O.card := card_sdiff_add_card_eq_card sub
    exact (card_le_card away).trans (by omega)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^21 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1025 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^21)^46 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^21 := prod_le_prod' small
    _ = (2^21)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

/-- Reserve two distinct entries per base other than 11. All four are
available by Clover, with no extra flag at 17. -/
theorem cnf_reserve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (low : ∀ p ∈ J, p = 11 ∨ (p ∉ S ∧ p < 2^21)) :
    8 ≤ (crdOutside n S \ J).card := by
  let R := S.erase 11
  have sub : R ⊆ S := erase_subset _ _
  have num : R.card = 4 := by
    unfold R
    rcases D.shape with e|e <;> rw [e] <;> decide
  have high := (clv_complete D large).2.2
  have height (s : ℕ) (sm : s ∈ R) : 2^1025 ≤ crdPower n s := by
    have lo : 17 ≤ s := by
      have ne := (mem_erase.mp sm).1
      rcases ctr_cases D (sub sm) with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact (by decide : (2:ℕ)^1025 ≤ 17^256).trans
      ((Nat.pow_le_pow_left lo 256).trans (cin_height D (sub sm) (high s sm)))
  choose! f mem out big hit using fun s (sm : s ∈ R) =>
    cnf_root D cost (sub sm) (high s sm) (height s sm)
  have inj : Set.InjOn f ↑R := by
    intro s sm t tm same
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [same]
    exact hit t tm
  have dis : Disjoint R (R.image f) := by
    apply disjoint_left.mpr
    intro p pm here
    obtain ⟨s, sm, rfl⟩ := mem_image.mp here
    exact out s sm (sub pm)
  have cover : R ∪ R.image f ⊆ crdOutside n S \ J := by
    intro p m
    rcases mem_union.mp m with h|h
    · refine mem_sdiff.mpr ⟨crd_cover D (sub h), fun here => ?_⟩
      rcases low p here with same | ⟨away, _⟩
      · exact (mem_erase.mp h).1 same
      exact away (sub h)
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem s sm, fun here => ?_⟩
    rcases low _ here with same | ⟨_, lt⟩
    · have m11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
      exact out s sm (same.symm ▸ m11)
    have ge := big s sm
    rw [(crl_plain D (mem s sm) (out s sm)).1] at ge
    exact lt.not_ge ge
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, num] at bound
  exact bound

#print axioms cnf_cap
#print axioms cnf_root
#print axioms cnf_reserve

end FiveSeedForest
