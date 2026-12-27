import DeutziaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t : ℕ} {S L C E F : Finset ℕ} {a b : Bool}

theorem deu_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    2 ≤ ((csmW n S b L).filter fun q => 58000 ≤ q).card := by
  have many := deu_many D large ha hb cap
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
  rw [cyn_card D] at many
  rw [roots.1.1] at count
  exact le_trans (by omega) (card_le_card inc)

theorem deu_bonus {W : Finset ℕ} (res : ∀ q ∈ W, q%6 = 1) :
    (251329/251314 : ℚ)^((W.filter fun q => 58000 ≤ q).card) ≤ ∏ p ∈ W, cynBonus p := by
  let R := W.filter fun q => 58000 ≤ q
  have sub : R ⊆ W := filter_subset _ _
  rw [←prod_const]
  apply le_trans _ (prod_le_prod_of_subset_of_one_le (f := cynBonus) sub
    (fun q _ => zero_le_one.trans (cyn_bonus q)) (fun q _ _ => cyn_bonus q))
  exact prod_le_prod (fun _ _ => by norm_num)
    (fun q qm => cyn_big (res q (sub qm)) (mem_filter.mp qm).2)

theorem deu_gain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    (cynGain m)^2 ≤ ∏ p ∈ csmW n S b L, cynBonus p := by
  intro m
  unfold cynGain
  split_ifs with cap
  · apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 251329/251314)
      (deu_extra D large ha hb roots cap))
    exact deu_bonus fun _ h => (crl_plain D (csm_mem h).1 (csm_mem h).2.1).2.2
  rw [one_pow]
  exact one_le_prod fun p _ => cyn_bonus p

def deuFixed (S : Finset ℕ) (a b : Bool) (m : ℕ) : ℚ := cypdFixed S a b * (cynGain m)^2

theorem deu_fixed_nonneg (S : Finset ℕ) (a b : Bool) (m : ℕ) : 0 ≤ deuFixed S a b m :=
  mul_nonneg (cypd_fixed_nonneg S a b) (sq_nonneg _)

theorem deu_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    deuFixed S a b m * csmRatio m (aubOdd S T) * cypF C ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  have gain := deu_gain D large (same ▸ ha) hb roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (cypd_binary D large).1
    (mul_nonneg (deu_fixed_nonneg S a b m) (pos.1.le.trans pos.2))).trans
      (cyn_compare D large ha hb roots eq sub gain)

theorem deu_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    deuFixed S a b m * ctoFloor b * cypF C * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      cwlBound m a * cypZ C := by
  intro m
  let B := ∏ q ∈ cypKeys n S a, cwlB q
  let A := ∏ q ∈ cypKeys n S a, cwlA q
  let P := arnRatio (anchorForest n S)
  let F := deuFixed S a b m
  have bp : 0 < B := prod_pos fun _ _ => (cwl_unit _).1
  have gain := deu_gain D large (same ▸ ha) hb roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  have bound : F * cypF C * P ≤ cwlBound m a * B :=
    cyn_compare D large ha hb roots eq Subset.rfl gain
  apply (mul_le_mul_iff_left₀ bp).mp
  change F * ctoFloor b * cypF C * A * B ≤ _
  calc
    _ = F * cypF C * (ctoFloor b * (B * A)) := by ring
    _ ≤ F * cypF C * (P * cypZ C) := mul_le_mul_of_nonneg_left (cyn_binary D large ha hb roots eq)
      (mul_nonneg (deu_fixed_nonneg S a b m) (pos.1.le.trans pos.2))
    _ = F * cypF C * P * cypZ C := (mul_assoc _ _ _).symm
    _ ≤ cwlBound m a * B * cypZ C := mul_le_mul_of_nonneg_right bound pos.1.le
    _ = _ := mul_right_comm _ _ _

/-- The same outside free set and binary key set must pass every prefix.
Check the ratio before constructing either filtered price list. -/
abbrev deuTests (t : ℕ) (a b : Bool) (v : ChvVector) (C F E : Finset ℕ) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  let W := deuFixed S a b m
  let U := cwlBound m a
  let r := csmRatio m M
  let h := crwH t v
  let g := fun s => h s - cypDebit a E s
  (∀ s ∈ S, cypDebit a E s ≤ h s) ∧
    W * r * cypF C ≤ U * (∏ q ∈ E, cwlB q) ∧
    W * ctoFloor b * cypF C * ((∏ q ∈ E, cwlA q) * cypWeight S a 0 F g) ≤ U * cypZ C ∧
    ctoFloor b * ((∏ q ∈ E, ctiY false q) * cypWeight S a 2 F g) ≤
      r * (1+1/2^30) * cypZ C

theorem deu_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (flags : cwlFlags ⊆ F) :
    let T := sourceForest n S 2
    let v := chvVector T t
    deuTests t b b v C F (cypKeys n S b ∩ F) := by
  intro T v
  let m := padicValNat 2 n+1-charge T 2
  have sub : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  have size : oddCost (crlLabels t) T = oddCost S T := by rw [←shape]
  have prod : chvProduct t v = aubOdd (crlLabels t) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  let E := cypKeys n S b ∩ F
  have paid : E ⊆ cypKeys n S b := inter_subset_left
  dsimp only [deuTests]
  rw [prod, ←index, ←shape]
  refine ⟨?_, deu_r D large ha hb rfl roots eq paid, ?_, ?_⟩
  · intro s sm
    rw [correct s sm]
    exact (Nat.le_add_left _ _).trans (cyp_count D large ha sm paid)
  · have first := cyp_paid (E := E) D large ha (by decide : 0 ≤ 2) flags rfl (crwH t v) correct
    have bounds := cyp_factors sub
    have nn := mul_nonneg (mul_nonneg (deu_fixed_nonneg S b b m) (cto_floor_pos b).le)
      (bounds.1.le.trans bounds.2)
    exact (mul_le_mul_of_nonneg_left first nn).trans (deu_a D large ha hb rfl roots eq)
  have last := cyp_paid (E := E) D large ha (by decide : 2 ≤ 2) flags rfl (crwH t v) correct
  exact (mul_le_mul_of_nonneg_left last (cto_floor_pos b).le).trans (cypd_y D large ha hb roots eq)

#print axioms deu_extra
#print axioms deu_bonus
#print axioms deu_gain
#print axioms deu_fixed_nonneg
#print axioms deu_r
#print axioms deu_a
#print axioms deu_tests

end FiveSeedForest
