import CryptanthusTiers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

abbrev cypInitial (t : ℕ) (a b : Bool) (v : ChvVector) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cypFixed S a b * ctoFloor b * crcWeight S a 0 (crwH t v) ≤ cwlBound m a

abbrev cypOuter (t : ℕ) (a b : Bool) (v : ChvVector) (C : Finset ℕ) : Prop :=
  let S := crlLabels t
  let m := Nat.log2 (chvProduct t v) + 1
  cypFixed S a b * ctoFloor b * cypF C * crcWeight S a 0 (crwH t v) ≤ cwlBound m a * cypZ C

/-- The same outside free set and binary key set must pass every prefix.
Check the ratio before constructing either filtered price list. -/
abbrev cypTests (t : ℕ) (a b : Bool) (v : ChvVector) (C F E : Finset ℕ) : Prop :=
  let S := crlLabels t
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  let W := cypFixed S a b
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

theorem cyp_initial (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (h : ℕ → ℕ) (correct : ∀ s ∈ S, h s = charge (sourceForest n S 2) s) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypFixed S a b * ctoFloor b * crcWeight S a 0 h ≤ cwlBound m a ∧
    cypFixed S a b * ctoFloor b * cypF C * crcWeight S a 0 h ≤ cwlBound m a * cypZ C := by
  intro m
  have small : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  obtain ⟨zp, zf⟩ := cyp_factors small
  have nn := mul_nonneg (cyp_fixed_nonneg S a b) (cto_floor_pos b).le
  have full : crcWeight S a 0 h ≤ ∏ q ∈ cypKeys n S a, cwlA q := by
    rw [cypKeys, prod_image (cyp_inj D large ha)]
    apply le_trans _ (crc_full D large ha)
    exact le_of_eq (prod_congr rfl fun s sm => by rw [correct s sm])
  have outer := (mul_le_mul_of_nonneg_left full (mul_nonneg nn (zp.le.trans zf))).trans
    (cyp_a D large cost ha hb roots eq)
  refine ⟨?_, outer⟩
  have pos : 0 ≤ crcWeight S a 0 h :=
    prod_nonneg fun _ sm => (cft_pos (cru_table D a (by decide : 0 ≤ 2) sm) _).le
  apply (mul_le_mul_iff_left₀ zp).mp
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zf nn) pos).trans outer

theorem cyp_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t) :
    let T := sourceForest n S 2
    let v := chvVector T t
    cypInitial t a b v ∧ ∃ C : Finset ℕ, C ⊆ {7,31,127} ∧ (b = true → 31 ∉ C) ∧
      cypOuter t a b v C ∧ ∀ F : Finset ℕ, cwlFlags ⊆ F →
        cypTests t a b v C F (cypKeys n S a ∩ F) := by
  intro T v
  obtain ⟨L, roots⟩ := cyp_select D large cost hb
  let C := ctoFree n S b L ∩ {7,31,127}
  obtain ⟨sub, skip, _, _⟩ := cyp_split_free (C := C) D hb (cyp_closed D hb roots) rfl
  have size : oddCost (crlLabels t) T = 10 := by rw [←shape]; exact cost
  have prod : chvProduct t v = aubOdd (crlLabels t) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  have initial := cyp_initial (C := C) D large cost ha hb roots rfl (crwH t v) correct
  refine ⟨?_, C, sub, skip, ?_, ?_⟩
  · dsimp only [cypInitial]
    rw [prod, ←index, ←shape]
    exact ⟨chv_lower D, initial.1⟩
  · dsimp only [cypOuter]
    rw [prod, ←index, ←shape]
    exact initial.2
  intro F flags
  let E := cypKeys n S a ∩ F
  have paid : E ⊆ cypKeys n S a := inter_subset_left
  dsimp only [cypTests]
  rw [prod, ←index, ←shape]
  refine ⟨?_, cyp_r D large cost ha hb roots rfl paid, ?_, ?_⟩
  · intro s sm
    rw [correct s sm]
    exact (Nat.le_add_left _ _).trans (cyp_count D large ha sm paid)
  · have first := cyp_paid (E := E) D large ha (by decide : 0 ≤ 2) flags rfl (crwH t v) correct
    have bounds := cyp_factors sub
    have nn := mul_nonneg (mul_nonneg (cyp_fixed_nonneg S a b) (cto_floor_pos b).le)
      (bounds.1.le.trans bounds.2)
    exact (mul_le_mul_of_nonneg_left first nn).trans (cyp_a D large cost ha hb roots rfl)
  have last := cyp_paid (E := E) D large ha (by decide : 2 ≤ 2) flags rfl (crwH t v) correct
  exact (mul_le_mul_of_nonneg_left last (cto_floor_pos b).le).trans (cyp_y D large cost ha hb roots rfl)

#print axioms cyp_initial
#print axioms cyp_tests

end FiveSeedForest
