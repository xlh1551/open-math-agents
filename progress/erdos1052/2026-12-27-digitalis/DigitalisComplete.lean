import DigitalisDenominator

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t : ℕ} {S L C E F : Finset ℕ} {a b : Bool}

theorem dgt_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (roots : cypdRoots n S b L)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    (if b then 5 else 4) ≤ ((csmW n S b L).filter fun q => 58000 ≤ q).card := by
  have many := dgt_nine D large ha hb shape cap
  have sub : L ⊆ deuBig n S := by
    intro p pm
    obtain ⟨po, out, ge, _⟩ := roots.1.2 p pm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, out⟩, (by decide : 58000 ≤ 90000).trans ge⟩
  have inc : deuBig n S \ L ⊆ (csmW n S b L).filter fun q => 58000 ≤ q := by
    intro p pm
    obtain ⟨big, miss⟩ := mem_sdiff.mp pm
    obtain ⟨po, ge⟩ := mem_filter.mp big
    have skip : p ∉ clvDrop b := by
      cases b <;> simp [clvDrop]
      omega
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, miss⟩, skip⟩, ge⟩
  have count := card_sdiff_add_card_eq_card sub
  rw [roots.1.1] at count
  apply le_trans _ (card_le_card inc)
  split_ifs at count ⊢ <;> omega

theorem dgt_gain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (roots : cypdRoots n S b L) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    (cynGain m)^(if b then 5 else 4 : ℕ) ≤ ∏ p ∈ csmW n S b L, cynBonus p := by
  intro m
  unfold cynGain
  by_cases cap : m ≤ 62
  · rw [if_pos cap]
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 251329/251314)
      (dgt_extra D large ha hb shape roots cap))
    exact deu_bonus fun _ h => (crl_plain D (csm_mem h).1 (csm_mem h).2.1).2.2
  rw [if_neg cap, one_pow]
  exact one_le_prod fun p _ => cyn_bonus p

def dgtFixed (S : Finset ℕ) (a b : Bool) (m : ℕ) : ℚ := cypdFixed S a b * (cynGain m)^(if b then 5 else 4 : ℕ)

theorem dgt_fixed_nonneg (S : Finset ℕ) (a b : Bool) (m : ℕ) : 0 ≤ dgtFixed S a b m :=
  mul_nonneg (cypd_fixed_nonneg S a b) (pow_nonneg (by unfold cynGain; split <;> norm_num) _)

theorem dgt_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (shape : S = crlLabels 53) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    dgtFixed S a b m * csmRatio m (aubOdd S T) * cypF C ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  have gain := dgt_gain D large (same ▸ ha) hb shape roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (cypd_binary D large).1
    (mul_nonneg (dgt_fixed_nonneg S a b m) (pos.1.le.trans pos.2))).trans
      (cyn_compare D large ha hb roots eq sub gain)

theorem dgt_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (shape : S = crlLabels 53) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    dgtFixed S a b m * ctoFloor b * cypF C * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      cwlBound m a * cypZ C := by
  intro m
  let B := ∏ q ∈ cypKeys n S a, cwlB q
  let A := ∏ q ∈ cypKeys n S a, cwlA q
  let P := arnRatio (anchorForest n S)
  let F := dgtFixed S a b m
  have bp : 0 < B := prod_pos fun _ _ => (cwl_unit _).1
  have gain := dgt_gain D large (same ▸ ha) hb shape roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  have bound : F * cypF C * P ≤ cwlBound m a * B :=
    cyn_compare D large ha hb roots eq Subset.rfl gain
  apply (mul_le_mul_iff_left₀ bp).mp
  change F * ctoFloor b * cypF C * A * B ≤ _
  calc
    _ = F * cypF C * (ctoFloor b * (B * A)) := by ring
    _ ≤ F * cypF C * (P * cypZ C) := mul_le_mul_of_nonneg_left (cyn_binary D large ha hb roots eq)
      (mul_nonneg (dgt_fixed_nonneg S a b m) (pos.1.le.trans pos.2))
    _ = F * cypF C * P * cypZ C := (mul_assoc _ _ _).symm
    _ ≤ cwlBound m a * B * cypZ C := mul_le_mul_of_nonneg_right bound pos.1.le
    _ = _ := mul_right_comm _ _ _

/-- The same outside free set and binary key set must pass every prefix.
Check the ratio before constructing either filtered price list. -/
abbrev dgtTests (t : ℕ) (a b : Bool) (v : ChvVector) (C F E : Finset ℕ) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  let W := dgtFixed S a b m
  let U := cwlBound m a
  let r := csmRatio m M
  let h := crwH t v
  let g := fun s => h s - cypDebit a E s
  (∀ s ∈ S, cypDebit a E s ≤ h s) ∧
    W * r * cypF C ≤ U * (∏ q ∈ E, cwlB q) ∧
    W * ctoFloor b * cypF C * ((∏ q ∈ E, cwlA q) * cypWeight S a 0 F g) ≤ U * cypZ C ∧
    ctoFloor b * ((∏ q ∈ E, ctiY false q) * cypWeight S a 2 F g) ≤
      r * (1+1/2^30) * cypZ C

theorem dgt_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (flags : cwlFlags ⊆ F) :
    let T := sourceForest n S 2
    let v := chvVector T 53
    dgtTests 53 b b v C F (cypKeys n S b ∩ F) := by
  intro T v
  let m := padicValNat 2 n+1-charge T 2
  have sub : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : chvProduct 53 v = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  let E := cypKeys n S b ∩ F
  have paid : E ⊆ cypKeys n S b := inter_subset_left
  dsimp only [dgtTests]
  rw [prod, ←index, ←shape]
  refine ⟨?_, dgt_r D large ha hb rfl shape roots eq paid, ?_, ?_⟩
  · intro s sm
    rw [correct s sm]
    exact (Nat.le_add_left _ _).trans (cyp_count D large ha sm paid)
  · have first := cyp_paid (E := E) D large ha (by decide : 0 ≤ 2) flags rfl (crwH 53 v) correct
    have bounds := cyp_factors sub
    have nn := mul_nonneg (mul_nonneg (dgt_fixed_nonneg S b b m) (cto_floor_pos b).le)
      (bounds.1.le.trans bounds.2)
    exact (mul_le_mul_of_nonneg_left first nn).trans (dgt_a D large ha hb rfl shape roots eq)
  have last := cyp_paid (E := E) D large ha (by decide : 2 ≤ 2) flags rfl (crwH 53 v) correct
  exact (mul_le_mul_of_nonneg_left last (cto_floor_pos b).le).trans (cypd_y D large ha hb roots eq)

#print axioms dgt_extra
#print axioms dgt_gain
#print axioms dgt_fixed_nonneg
#print axioms dgt_r
#print axioms dgt_a
#print axioms dgt_tests

end FiveSeedForest
