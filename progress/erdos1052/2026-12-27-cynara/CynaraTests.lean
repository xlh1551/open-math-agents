import CynaraCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

abbrev cynInitial (t : ℕ) (a b : Bool) (v : ChvVector) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cynFixed S a b m * ctoFloor b * crcWeight S a 0 (crwH t v) ≤ cwlBound m a

abbrev cynOuter (t : ℕ) (a b : Bool) (v : ChvVector) (C : Finset ℕ) : Prop :=
  let S := crlLabels t
  let m := Nat.log2 (chvProduct t v) + 1
  cynFixed S a b m * ctoFloor b * cypF C * crcWeight S a 0 (crwH t v) ≤ cwlBound m a * cypZ C

/-- The same outside free set and binary key set must pass every prefix.
Check the ratio before constructing either filtered price list. -/
abbrev cynTests (t : ℕ) (a b : Bool) (v : ChvVector) (C F E : Finset ℕ) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  let W := cynFixed S a b m
  let U := cwlBound m a
  let r := csmRatio m M
  let h := crwH t v
  let g := fun s => h s - cypDebit a E s
  (∀ s ∈ S, cypDebit a E s ≤ h s) ∧
    W * r * cypF C ≤ U * (∏ q ∈ E, cwlB q) ∧
    W * ctoFloor b * cypF C * ((∏ q ∈ E, cwlA q) * cypWeight S a 0 F g) ≤ U * cypZ C ∧
    ctoFloor b * ((∏ q ∈ E, ctiY false q) * cypWeight S a 2 F g) ≤
      r * (1+1/2^30) * cypZ C

variable {n t : ℕ} {a b : Bool} {S L C : Finset ℕ}

theorem cyn_initial (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (h : ℕ → ℕ) (correct : ∀ s ∈ S, h s = charge (sourceForest n S 2) s) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cynFixed S a b m * ctoFloor b * crcWeight S a 0 h ≤ cwlBound m a ∧
    cynFixed S a b m * ctoFloor b * cypF C * crcWeight S a 0 h ≤ cwlBound m a * cypZ C := by
  intro m
  have small : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  obtain ⟨zp, zf⟩ := cyp_factors small
  have nn := mul_nonneg (cyn_fixed_nonneg S a b m) (cto_floor_pos b).le
  have full : crcWeight S a 0 h ≤ ∏ q ∈ cypKeys n S a, cwlA q := by
    rw [cypKeys, prod_image (cyp_inj D large ha)]
    apply le_trans _ (crc_full D large ha)
    exact le_of_eq (prod_congr rfl fun s sm => by rw [correct s sm])
  have outer := (mul_le_mul_of_nonneg_left full (mul_nonneg nn (zp.le.trans zf))).trans
    (cyn_a D large ha hb same roots eq)
  refine ⟨?_, outer⟩
  have pos : 0 ≤ crcWeight S a 0 h :=
    prod_nonneg fun _ sm => (cft_pos (cru_table D a (by decide : 0 ≤ 2) sm) _).le
  apply (mul_le_mul_iff_left₀ zp).mp
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zf nn) pos).trans outer

theorem cyn_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t) :
    let T := sourceForest n S 2
    let v := chvVector T t
    cynInitial t a b v ∧ ∃ L, cypdRoots n S b L ∧ ∃ C : Finset ℕ,
      C = ctoFree n S b L ∩ {7,31,127} ∧ C ⊆ {7,31,127} ∧ (b = true → 31 ∉ C) ∧
      cynOuter t a b v C ∧ ∀ F : Finset ℕ, cwlFlags ⊆ F →
        cynTests t a b v C F (cypKeys n S a ∩ F) := by
  intro T v
  obtain ⟨L, roots⟩ := cypd_select D large hb
  let C := ctoFree n S b L ∩ {7,31,127}
  let m := padicValNat 2 n+1-charge T 2
  obtain ⟨sub, skip, _, _⟩ := cyp_split_free (C := C) D hb (cyp_closed D hb roots.1) rfl
  have size : oddCost (crlLabels t) T = oddCost S T := by rw [←shape]
  have prod : chvProduct t v = aubOdd (crlLabels t) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  have initial := cyn_initial (C := C) D large ha hb same roots rfl (crwH t v) correct
  refine ⟨?_, L, roots, C, rfl, sub, skip, ?_, ?_⟩
  · dsimp only [cynInitial]
    rw [prod, ←index, ←shape]
    exact ⟨chv_lower D, initial.1⟩
  · dsimp only [cynOuter]
    rw [prod, ←index, ←shape]
    exact initial.2
  intro F flags
  let E := cypKeys n S a ∩ F
  have paid : E ⊆ cypKeys n S a := inter_subset_left
  dsimp only [cynTests]
  rw [prod, ←index, ←shape]
  refine ⟨?_, cyn_r D large ha hb same roots rfl paid, ?_, ?_⟩
  · intro s sm
    rw [correct s sm]
    exact (Nat.le_add_left _ _).trans (cyp_count D large ha sm paid)
  · have first := cyp_paid (E := E) D large ha (by decide : 0 ≤ 2) flags rfl (crwH t v) correct
    have bounds := cyp_factors sub
    have nn := mul_nonneg (mul_nonneg (cyn_fixed_nonneg S a b m) (cto_floor_pos b).le)
      (bounds.1.le.trans bounds.2)
    exact (mul_le_mul_of_nonneg_left first nn).trans (cyn_a D large ha hb same roots rfl)
  have last := cyp_paid (E := E) D large ha (by decide : 2 ≤ 2) flags rfl (crwH t v) correct
  exact (mul_le_mul_of_nonneg_left last (cto_floor_pos b).le).trans (cypd_y D large ha hb roots rfl)

#print axioms cyn_initial
#print axioms cyn_tests

end FiveSeedForest
