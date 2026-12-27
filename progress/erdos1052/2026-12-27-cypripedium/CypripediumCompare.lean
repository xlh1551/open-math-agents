import CypripediumRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L C E R : Finset ℕ} {a b : Bool}

def cypdTail : ℚ := 1 - 5/2^18

theorem cypd_nonneg (a : Bool) : 0 ≤ cypdTail * cinPair a := by
  cases a <;> norm_num [cypdTail, cinPair]

theorem cypd_far (size : R.card ≤ 5) (high : ∀ q ∈ R, 2^18 < q) :
    cypdTail ≤ arnRatio R := by
  have small (q : ℕ) (qm : q ∈ R) : arn_weight q ≤ 1/(2:ℚ)^18 := by
    have lo : (2:ℚ)^18+1 ≤ q := by exact_mod_cast (show 2^18+1 ≤ q from high q qm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have bound : (∑ q ∈ R, arn_weight q) ≤ (5:ℚ)/2^18 := by
    calc
      _ ≤ ∑ _q ∈ R, 1/(2:ℚ)^18 := sum_le_sum small
      _ = (R.card:ℚ)/2^18 := by rw [sum_const, nsmul_eq_mul, ←mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have deficit := arn_deficit R (fun q qm => lt_trans (by decide : 1 < (2:ℕ)^18) (high q qm))
  unfold cypdTail arnRatio
  linarith only [deficit, bound]

theorem cypd_tail (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) :
    cypdTail * cinPair b * arnRatio (csmW n S b L) ≤ arnRatio (crdOutside n S \ S) := by
  have sub : L ⊆ crdOutside n S \ S := fun q h =>
    mem_sdiff.mpr ⟨(roots.1.2 q h).1, (roots.1.2 q h).2.1⟩
  have size : L.card ≤ 5 := by rw [roots.1.1]; split <;> decide
  have high (q : ℕ) (qm : q ∈ L) : 2^18 < q := by
    obtain ⟨m, out, _⟩ := roots.1.2 q qm
    have ge := roots.2 q qm
    have res := (crl_plain D m out).2.2
    omega
  have split : arnRatio (csmJ n S L) * arnRatio L =
      arnRatio (crdOutside n S \ S) := prod_sdiff sub
  rw [mul_assoc, ←cyp_pair D hb roots.1, ←split, mul_comm cypdTail]
  exact mul_le_mul_of_nonneg_left (cypd_far size high) (prod_nonneg fun _ _ => by positivity)

/-- The previous cost bound already gives the dyadic correction needed at
every cost. The upper bound on m used for the old roots is no longer needed. -/
theorem cypd_dyadic (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^30 := by
  have lo : 30 ≤ padicValNat 2 n := by
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    have many : 11^11 ≤ aubOdd S T :=
      (Nat.pow_le_pow_right (by decide : 0 < 11) (cym_complete D large)).trans (crs_limits D T).1
    have first : 2^38 < 2^m := lt_of_le_of_lt ((by decide : 2^38 ≤ 11^11).trans many) (crs_price D).1
    have bound := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp first
    unfold m at bound
    omega
  have le : (2:ℚ)^30 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) lo
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)

/-- Retain the binary ratio on both sides for the tests after the first cut. -/
theorem cypd_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    let r := csmRatio m (aubOdd S T)
    r ≤ arnRatio (anchorForest n S) ∧ arnRatio (anchorForest n S) ≤ r * (1+1/2^30) := by
  intro T m r
  let e := padicValNat 2 n
  let M := aubOdd S T
  let R := arnRatio (anchorForest n S)
  have pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 11^oddCost S T) (crs_limits D T).1
  have eq : R = r * (1+1/2^e) := by
    have frac : 1+(1:ℚ)/2^e = (2^e+1)/2^e := by
      rw [add_div, div_self (by positivity : (2:ℚ)^e ≠ 0)]
    change R = (2 * (2:ℚ)^m / (3*M)) * (1+1/2^e)
    rw [frac, div_mul_div_comm, eq_div_iff (by positivity)]
    calc
      _ = (3:ℚ) * M * R * 2^e := by ring
      _ = _ := chv_identity D
  have nn : 0 ≤ r := by unfold r csmRatio; positivity
  rw [show arnRatio (anchorForest n S) = _ from eq]
  exact ⟨le_mul_of_one_le_right nn (le_add_of_nonneg_right (by positivity)),
    mul_le_mul_of_nonneg_left (cypd_dyadic D large) nn⟩

theorem cypd_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) : arnRatio (clvU n S) ≤ csmU a := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have lo : csmExp a ≤ n.factorization 11 := by
    unfold csmExp
    split_ifs with on
    · exact (ha.mp on).ge
    by_cases four : 4 ∣ n.factorization 11
    · exact (by decide : 6 ≤ 512).trans (Nat.le_of_dvd pos (cne_bridge D four))
    have ne := mt ha.mpr on
    have even := cst_even D sm
    omega
  rw [clv_split D, cin_identity D, csmU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cypd_dyadic D large) (by norm_num))
    (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

theorem cypd_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : cypdRoots n S b L) :
    cypdTail * cinPair b * (arnRatio (anchorForest n S) * arnRatio (csmW n S b L)) ≤ csmU a := by
  have upper := cypd_upper D large ha
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (cypd_tail D hb roots)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

/-- Apply a weighted lower bound for the two disjoint forests, at any
rate at least one. Only the binary index and the two flags at 11 then remain. -/
theorem cypd_complete {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : cypdRoots n S b L) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ csmW n S b L, branchCost q) *
      (arnRatio (anchorForest n S) * arnRatio (csmW n S b L))) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    l^csmD b * (cypdTail * cinPair b * z) ≤ l^m * csmU a := by
  intro m
  let v := ∑ q ∈ csmW n S b L, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (csmW n S b L)
  let T := cypdTail * cinPair b
  have nn : 0 ≤ l := zero_le_one.trans rate
  have step : l^(v+csmD b) ≤ l^m := pow_le_pow_right₀ rate (cyp_budget D hb roots.1)
  have cmp : T * G ≤ csmU a := cypd_compare D large ha hb roots
  calc
    l^csmD b * (T * z) ≤ l^csmD b * (T * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (cypd_nonneg b)) (pow_nonneg nn _)
    _ = l^(v+csmD b) * (T * G) := by rw [pow_add]; ring
    _ ≤ l^(v+csmD b) * csmU a := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * csmU a := mul_le_mul_of_nonneg_right step (by unfold csmU; positivity)

def cypdFixed (S : Finset ℕ) (a b : Bool) : ℚ :=
  ctiL true ^ csmD b * (cypdTail * cinPair b * cwlBase S a)

theorem cypd_fixed_nonneg (S : Finset ℕ) (a b : Bool) : 0 ≤ cypdFixed S a b :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (mul_nonneg (cypd_nonneg b) (cwl_base_pos S a).le)

theorem cypd_basic {u : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (nn : 0 ≤ u)
    (free : u ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q)) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypdFixed S a b * u * (∏ q ∈ cedPaid n S, cwlA (cwlKey a q)) ≤ cwlBound m a := by
  intro m
  have step := cyp_cost D large ha (cyp_closed D hb roots.1)
  have first := mul_le_mul step free nn
    ((mul_nonneg (cwl_base_pos S a).le
      (prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le)).trans step)
  rw [mul_mul_mul_comm (∏ q ∈ cedPaid n S, ctiY false q)] at first
  unfold cedPaid cedFree ctoPaid ctoFree at first
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not] at first
  apply le_trans _ (cypd_complete D large ha hb roots (cti_rate true)
    (cti_complete D (cyp_closed D hb roots.1)))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left first (cypd_nonneg b))
    (pow_nonneg (zero_le_one.trans (cti_rate true)) (csmD b)))
  unfold cypdFixed cedPaid
  exact le_of_eq (by ring)

theorem cypd_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypdFixed S a b * ctoFloor b * cypF C * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      cwlBound m a * cypZ C := by
  intro m
  obtain ⟨sub, _, left, right⟩ := cyp_split_free D hb (cyp_closed D hb roots.1) eq
  obtain ⟨zp, zf⟩ := cyp_factors sub
  let X := ∏ q ∈ cedFree n S, ctiY false q
  let Y := ∏ q ∈ ctoFree n S b L, ctiFactor true q
  let A := ∏ q ∈ cedPaid n S, cwlA (cwlKey a q)
  have xp : 0 ≤ X := prod_nonneg fun _ h => (cti_y_pos false (ced_form D h).1.one_lt).le
  have fp := zp.le.trans zf
  have ap : 0 ≤ A := prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le
  have step : ctoFloor b * cypF C ≤ X * cypZ C * Y :=
    mul_le_mul left right fp (mul_nonneg xp zp.le)
  have bound : cypdFixed S a b * (X * Y) * A ≤ cwlBound m a :=
    cypd_basic D large ha hb roots (mul_nonneg xp (fp.trans right)) le_rfl
  rw [cypKeys, prod_image (cyp_inj D large ha), mul_assoc (cypdFixed S a b)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left step (cypd_fixed_nonneg S a b)) ap)
  apply le_trans _ (mul_le_mul_of_nonneg_right bound zp.le)
  change cypdFixed S a b * (X * cypZ C * Y) * A ≤ _
  exact le_of_eq (by ring)

/-- The binary ratio also bounds the room left for outside paid terminals.
The baseline is charged only against the chosen binary flags and the outside. -/
theorem cypd_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cypdFixed S a b * csmRatio m (aubOdd S T) * cypF C ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  let r := csmRatio m (aubOdd S T)
  let P := arnRatio (anchorForest n S)
  let Z := ∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q
  let B := ∏ q ∈ E, cwlB q
  let G := ctiL true ^ csmD b * (cypdTail * cinPair b)
  have base : cwlBase S a * cypF C ≤ B * Z :=
    cyp_flag D large ha hb (cyp_closed D hb roots.1) eq sub
  have rp : 0 ≤ r := by unfold r csmRatio; positivity
  have gp : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (cypd_nonneg b)
  have bp : 0 ≤ B := prod_nonneg fun _ _ => (cwl_unit _).1.le
  have bound : G * (P * Z) ≤ cwlBound m a := by
    unfold G
    rw [mul_assoc]
    apply cypd_complete D large ha hb roots (cti_rate true)
    rw [mul_left_comm (ctiL true ^ _)]
    exact mul_le_mul_of_nonneg_left (cti_weight true D (cyp_closed D hb roots.1))
      (prod_nonneg fun _ _ => by positivity)
  calc
    cypdFixed S a b * r * cypF C = G * (cwlBase S a * cypF C * r) := by unfold cypdFixed G; ring
    _ ≤ G * ((B * Z) * P) := mul_le_mul_of_nonneg_left
      (mul_le_mul base (cypd_binary D large).1 rp (mul_nonneg bp (prod_nonneg fun _ h =>
        (cti_factor_pos true (ced_spec D (csm_sub D b L (mem_filter.mp h).1)).1.one_lt).le))) gp
    _ = G * (P * Z) * B := by ring
    _ ≤ cwlBound m a * B := mul_le_mul_of_nonneg_right bound bp

theorem cypd_binary_y {z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (nn : 0 ≤ z) (free : ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) * z) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ctoFloor b * (∏ q ∈ cedPaid n S, ctiY false q) ≤ csmRatio m (aubOdd S T) * (1+1/2^30) * z := by
  intro T m
  rw [mul_comm (ctoFloor b)]
  apply le_trans (mul_le_mul_of_nonneg_left free
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D h).1.one_lt).le))
  rw [←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((cti_binary D).trans (cypd_binary D large).2) nn)
  unfold cedFree cedPaid
  rw [prod_filter_mul_prod_filter_not]

theorem cypd_y (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ctoFloor b * (∏ q ∈ cypKeys n S a, ctiY false q) ≤
      csmRatio m (aubOdd S T) * (1+1/2^30) * cypZ C := by
  intro T m
  obtain ⟨sub, _, free, _⟩ := cyp_split_free D hb (cyp_closed D hb roots.1) eq
  rw [cypKeys, prod_image (cyp_inj D large ha)]
  apply le_trans _ (cypd_binary_y D large (cyp_factors sub).1.le free)
  exact mul_le_mul_of_nonneg_left (prod_le_prod
    (fun _ h => (cwl_pos a (cis_left D h).1.one_lt).le)
    (fun _ h => cwl_left D large ha h)) (cto_floor_pos b).le

#print axioms cypd_nonneg
#print axioms cypd_far
#print axioms cypd_tail
#print axioms cypd_dyadic
#print axioms cypd_binary
#print axioms cypd_upper
#print axioms cypd_compare
#print axioms cypd_complete
#print axioms cypd_fixed_nonneg
#print axioms cypd_basic
#print axioms cypd_a
#print axioms cypd_r
#print axioms cypd_binary_y
#print axioms cypd_y

end FiveSeedForest
