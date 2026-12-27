import DimorphothecaPrice
import DimorphothecaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L : Finset ℕ}

theorem dml_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ clvU n S) (closed : chrClosed n S (csmW n S true L)) :
    1001/1000 * cwlBase S true * (∏ q ∈ cypKeys n S true, cwlA q) ≤
      (∏ q ∈ cedPaid n S, ctiY false q) * (∏ q ∈ ctoPaid n S true L, cynPrice q) := by
  rw [cypKeys, prod_image (cyp_inj D large ha)]
  have pos : 0 ≤ ∏ q ∈ cedPaid n S, cwlA (cwlKey true q) :=
    prod_nonneg fun _ h => (cwl_a_pos true (cis_left D h).1.one_lt).le
  apply le_trans (mul_le_mul_of_nonneg_right (dml_joint D large ha shape out closed) pos)
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun q h => mul_nonneg (dml_unit _).1.le
      (cwl_a_pos true (cis_left D h).1.one_lt).le) (fun _ h => dml_binary D large ha shape out h))
    (prod_nonneg fun _ h => (cyn_price_pos (cyp_right D closed h).1.one_lt).le)

theorem dml_total (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (out : 373 ∉ clvU n S)
    (closed : chrClosed n S (csmW n S true L)) (empty : ctoFree n S true L ∩ {7,31,127} = ∅) :
    1001/1000 * cwlBase S true * (∏ q ∈ cypKeys n S true, cwlA q) * ctoFloor true ≤
      arnRatio (anchorForest n S) * (∏ q ∈ arn_terminals (csmW n S true L), cynPrice q) := by
  have left := (cyp_split_free D hb closed empty.symm).2.2.1
  have right := cyn_free D closed empty.symm
  simp only [cypZ, cypF, prod_empty, mul_one] at left right
  have free := mul_le_mul left right zero_le_one ((cto_floor_pos true).le.trans left)
  rw [mul_one] at free
  have step := dml_cost D large ha shape out closed
  have pos : 0 ≤ (∏ q ∈ cedPaid n S, ctiY false q) * (∏ q ∈ ctoPaid n S true L, cynPrice q) :=
    mul_nonneg (prod_nonneg fun _ h => (cti_y_pos false (cis_left D h).1.one_lt).le)
      (prod_nonneg fun _ h => (cyn_price_pos (cyp_right D closed h).1.one_lt).le)
  apply le_trans (mul_le_mul step free (cto_floor_pos true).le pos)
  rw [mul_mul_mul_comm]
  unfold cedPaid cedFree ctoPaid ctoFree
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not]
  exact mul_le_mul_of_nonneg_right (cti_binary D)
    (prod_nonneg fun _ h => (cyn_price_pos (ced_spec D (closed.1 (mem_filter.mp h).1)).1.one_lt).le)

theorem dml_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (out : 373 ∉ clvU n S)
    (roots : cypdRoots n S true L) (empty : ctoFree n S true L ∩ {7,31,127} = ∅) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    1001/1000 * dgtFixed S true true m * ctoFloor true * (∏ q ∈ cypKeys n S true, cwlA q) ≤
      cwlBound m true := by
  intro m
  let W := csmW n S true L
  let P := arnRatio (anchorForest n S)
  let Z := ∏ q ∈ arn_terminals W, cynPrice q
  let R := ∏ p ∈ W, cynBonus p
  let A := ∏ q ∈ cypKeys n S true, cwlA q
  let G := ctiL true ^ csmD true * (cypdTail * cinPair true)
  have closed := cyp_closed D hb roots.1
  have base : 1001/1000 * cwlBase S true * A * ctoFloor true ≤ P * Z :=
    dml_total D large ha hb shape out closed empty
  have pp : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  have gp : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (cypd_nonneg true)
  have zp : 0 ≤ Z :=
    prod_nonneg fun _ h => (cyn_price_pos (ced_spec D (closed.1 (mem_filter.mp h).1)).1.one_lt).le
  have gain : (cynGain m)^5 ≤ R := dgt_gain D large ha hb shape roots
  have nn : 0 ≤ (cynGain m)^5 := pow_nonneg (by unfold cynGain; split <;> norm_num) _
  have bound : G * (P * (R * Z)) ≤ cwlBound m true := by
    unfold G
    rw [mul_assoc]
    apply cypd_complete D large ha hb roots (cti_rate true)
    rw [mul_left_comm (ctiL true ^ _)]
    exact mul_le_mul_of_nonneg_left (cyn_weight D closed) pp
  calc
    _ = G * ((1001/1000 * cwlBase S true * A * ctoFloor true) * (cynGain m)^5) := by
      unfold dgtFixed cypdFixed G A
      simp only [if_true]
      ring
    _ ≤ G * ((P * Z) * R) := mul_le_mul_of_nonneg_left (mul_le_mul base gain nn (mul_nonneg pp zp)) gp
    _ = G * (P * (R * Z)) := by ring
    _ ≤ _ := bound

/-- In the low case there really is an ordinary prime 373. Its binary
membership is still determined by the paid flags. -/
theorem dml_mem (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : true = true ↔ ¬4 ∣ n.factorization 11) :
    373 ∈ clvU n S := by
  by_contra out
  obtain ⟨shape, ha⟩ := cyt_cases D large cost hb
  obtain ⟨L, roots, hit⟩ := dia_table D large cost hb
  have empty : ctoFree n S true L ∩ {7,31,127} = ∅ := (dia_check true _ hit).1
  rw [empty] at hit
  apply dml_excl hit
  let T := sourceForest n S 2
  let v := chvVector T 53
  let m := padicValNat 2 n+1-charge T 2
  let E := cypKeys n S true ∩ cytFlags true
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : chvProduct 53 v = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  have correct := crw_equal ht T
  rw [←shape] at prod correct
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  have first := cyp_paid (E := E) D large ha (by decide : 0 ≤ 2) (dia_flags true) rfl (crwH 53 v) correct
  have nn := mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 1001/1000)
    (dgt_fixed_nonneg S true true m)) (cto_floor_pos true).le
  dsimp only [dmlTest]
  rw [prod, ←index, ←shape]
  simp only [cypF, cypZ, prod_empty, mul_one]
  exact (mul_le_mul_of_nonneg_left first nn).trans (dml_a D large ha hb shape out roots empty)

#print axioms dml_cost
#print axioms dml_total
#print axioms dml_a
#print axioms dml_mem

end FiveSeedForest
