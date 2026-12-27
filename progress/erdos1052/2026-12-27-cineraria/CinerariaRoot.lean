import ChrysanthemumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S J : Finset ℕ} {a b : Bool}

theorem cin_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 5) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 32 := by
  let T := sourceForest n S 2
  let m := padicValNat 2 n + 1 - charge T 2
  have lim := (crs_limits D (sourceForest n S 2)).2
  rw [cost] at lim
  have lt : 2 * 2^m < 2 * 2^33 :=
    (chv_lower D).trans_le ((Nat.mul_le_mul_left 3 lim).trans (by decide : 3 * 79^5 ≤ 2 * 2^33))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (Nat.lt_of_mul_lt_mul_left lt))

-- At cost five there are at most 27 outside primes other than the repeated
-- bases. A shift of height at least 2^1025 cannot be supplied below 2^32.
theorem cin_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 5)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1025 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^32 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 32 := cin_cap D cost
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have away : L ⊆ O \ S := by
    intro p h
    obtain ⟨po, ph⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨po, fun ps => crs_avoid D high ps ph⟩
  have bound : L.card ≤ 27 := by
    have total : O.card ≤ 32 := count.trans cap
    have split : (O \ S).card + S.card = O.card := card_sdiff_add_card_eq_card sub
    exact (card_le_card away).trans (by omega)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^32 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1025 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^32)^27 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^32 := prod_le_prod' small
    _ = (2^32)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

/-- Reserve two distinct entries per high base. In the exceptional case the
chosen set may include 11 even when its prime power itself exceeds 2^32. -/
theorem cin_reserve (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17)
    (low : ∀ p ∈ J, (p = 11 ∧ a = true) ∨ (p ∉ S ∧ p < 2^32)) :
    10 - chcOff a b ≤ (crdOutside n S \ J).card := by
  let R := chcHigh S a b
  have sub : R ⊆ S := filter_subset _ _
  have eq : 10 - chcOff a b = R.card + R.card := by
    unfold R
    rcases D.shape with e|e <;> rw [e] <;> cases a <;> cases b <;> decide
  choose! f mem out big hit using fun s (sm : s ∈ R) =>
    cin_root D cost (sub sm) (chc_high D ha hb sm).1 (chc_high D ha hb sm).2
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
      rcases low p here with ⟨same, on⟩ | ⟨away, _⟩
      · exact Bool.noConfusion (((mem_filter.mp h).2.1 same).symm.trans on)
      exact away (sub h)
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem s sm, fun here => ?_⟩
    rcases low _ here with ⟨same, _⟩ | ⟨_, lt⟩
    · have m11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
      exact out s sm (same.symm ▸ m11)
    have ge := big s sm
    rw [(crl_plain D (mem s sm) (out s sm)).1] at ge
    exact lt.not_ge ge
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, ←eq] at bound
  exact bound

#print axioms cin_cap
#print axioms cin_root
#print axioms cin_reserve

end FiveSeedForest
