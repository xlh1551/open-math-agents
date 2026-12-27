import CryptanthusFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S L C E V : Finset ℕ} {a b : Bool}

theorem cyp_paid_outside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L)) (h : q ∈ ctoPaid n S b L) :
    cwlB (cwlKey a q) ≤ ctiFactor true q := by
  have el := cyp_right D closed h
  have qm := csm_sub D b L (mem_filter.mp (mem_filter.mp h).1).1
  apply le_trans (cwl_surrogate D large ha qm el).2
  rcases cto_hit D el with mem|big
  · exact cwl_paid mem
  rw [cwl_default big]
  exact cti_tail el.2.1 (by omega)

/-- For the binary part of the baseline one can use any subset V.
The two uses are the entire paid set and the selected flags. -/
theorem cyp_joint (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L)) (sub : V ⊆ cedPaid n S) :
    cwlBase S a ≤ (∏ q ∈ V, cwlB (cwlKey a q)) *
      (∏ q ∈ ctoPaid n S b L, ctiFactor true q) := by
  let U := V ∪ ctoPaid n S b L
  let Z := U.image (cwlKey a)
  have dis : Disjoint V (ctoPaid n S b L) := (cto_paid_disjoint n S b L).mono_left sub
  have ordinary (q : ℕ) (h : q ∈ U) : q ∈ clvU n S := by
    rcases mem_union.mp h with left|right
    · exact ced_anchor n S (ctr_member (sub left))
    exact csm_sub D b L (mem_filter.mp (mem_filter.mp right).1).1
  have inj : Set.InjOn (cwlKey a) ↑U := fun q qm r rm =>
    cwl_inj D large ha (ordinary q qm) (ordinary r rm)
  have eligible (q : ℕ) (h : q ∈ U) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D (sub left)
    exact cyp_right D closed right
  calc
    _ ≤ ∏ q ∈ cwlZ S a, cwlB q := cwl_baseline D a
    _ = ∏ q ∈ cwlZ S a ∪ Z, cwlB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      obtain ⟨p, pm, rfl⟩ := mem_image.mp ((mem_union.mp qm).resolve_left miss)
      exact cwl_default ((cwl_hit D a (eligible p pm)).resolve_left miss)
    _ ≤ ∏ q ∈ Z, cwlB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (cwl_unit q).1.le) (fun q _ _ => (cwl_unit q).2)
    _ = ∏ q ∈ U, cwlB (cwlKey a q) := prod_image inj
    _ ≤ _ := by
      unfold U
      rw [prod_union dis]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod (fun _ _ => (cwl_unit _).1.le)
          (fun _ h => cyp_paid_outside D large ha closed h))
        (prod_nonneg fun _ _ => (cwl_unit _).1.le)

theorem cyp_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L)) :
    cwlBase S a * (∏ q ∈ cedPaid n S, cwlA (cwlKey a q)) ≤
      (∏ q ∈ cedPaid n S, ctiY false q) * (∏ q ∈ ctoPaid n S b L, ctiFactor true q) := by
  have pos : 0 ≤ ∏ q ∈ cedPaid n S, cwlA (cwlKey a q) :=
    prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le
  apply le_trans (mul_le_mul_of_nonneg_right (cyp_joint D large ha closed Subset.rfl) pos)
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun q h => mul_nonneg (cwl_unit _).1.le
      (cwl_a_pos a (cis_left D h).1.one_lt).le) (fun _ h => cwl_binary D large ha h))
    (prod_nonneg fun _ h => (cti_factor_pos true (cyp_right D closed h).1.one_lt).le)

def cypFixed (S : Finset ℕ) (a b : Bool) : ℚ :=
  ctiL true ^ csmD b * (cypTail * cinPair b * cwlBase S a)

theorem cyp_fixed_nonneg (S : Finset ℕ) (a b : Bool) : 0 ≤ cypFixed S a b :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (mul_nonneg (cyp_nonneg b) (cwl_base_pos S a).le)

theorem cyp_basic {u : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) (nn : 0 ≤ u)
    (free : u ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q)) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypFixed S a b * u * (∏ q ∈ cedPaid n S, cwlA (cwlKey a q)) ≤ cwlBound m a := by
  intro m
  have step := cyp_cost D large ha (cyp_closed D hb roots)
  have first := mul_le_mul step free nn
    ((mul_nonneg (cwl_base_pos S a).le
      (prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le)).trans step)
  rw [mul_mul_mul_comm (∏ q ∈ cedPaid n S, ctiY false q)] at first
  unfold cedPaid cedFree ctoPaid ctoFree at first
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not] at first
  apply le_trans _ (cyp_complete D large cost ha hb roots (cti_rate true)
    (cti_complete D (cyp_closed D hb roots)))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left first (cyp_nonneg b))
    (pow_nonneg (zero_le_one.trans (cti_rate true)) (csmD b)))
  unfold cypFixed cedPaid
  exact le_of_eq (by ring)

noncomputable def cypKeys (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (cedPaid n S).image (cwlKey a)

def cypDebit (a : Bool) (E : Finset ℕ) (s : ℕ) : ℕ :=
  ∑ q ∈ E, cruMult a q s

theorem cyp_inj (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    Set.InjOn (cwlKey a) ↑(cedPaid n S) :=
  fun _ p _ q => cwl_inj D large ha (ced_anchor n S (ctr_member p))
    (ced_anchor n S (ctr_member q))

theorem cyp_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (sm : s ∈ S) (sub : E ⊆ cypKeys n S a) :
    cypDebit a (cypKeys n S a \ E) s + cypDebit a E s ≤ charge (sourceForest n S 2) s := by
  rw [cypDebit, cypDebit, sum_sdiff sub, cypKeys, sum_image (cyp_inj D large ha)]
  exact crc_count D a sm Subset.rfl

theorem cyp_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypFixed S a b * ctoFloor b * cypF C * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      cwlBound m a * cypZ C := by
  intro m
  obtain ⟨sub, _, left, right⟩ := cyp_split_free D hb (cyp_closed D hb roots) eq
  obtain ⟨zp, zf⟩ := cyp_factors sub
  let X := ∏ q ∈ cedFree n S, ctiY false q
  let Y := ∏ q ∈ ctoFree n S b L, ctiFactor true q
  let A := ∏ q ∈ cedPaid n S, cwlA (cwlKey a q)
  have xp : 0 ≤ X := prod_nonneg fun _ h => (cti_y_pos false (ced_form D h).1.one_lt).le
  have fp := zp.le.trans zf
  have ap : 0 ≤ A := prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le
  have step : ctoFloor b * cypF C ≤ X * cypZ C * Y :=
    mul_le_mul left right fp (mul_nonneg xp zp.le)
  have bound : cypFixed S a b * (X * Y) * A ≤ cwlBound m a :=
    cyp_basic D large cost ha hb roots (mul_nonneg xp (fp.trans right)) le_rfl
  rw [cypKeys, prod_image (cyp_inj D large ha), mul_assoc (cypFixed S a b)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left step (cyp_fixed_nonneg S a b)) ap)
  apply le_trans _ (mul_le_mul_of_nonneg_right bound zp.le)
  change cypFixed S a b * (X * cypZ C * Y) * A ≤ _
  exact le_of_eq (by ring)

theorem cyp_flag (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (closed : chrClosed n S (csmW n S b L))
    (eq : C = ctoFree n S b L ∩ {7,31,127}) (sub : E ⊆ cypKeys n S a) :
    cwlBase S a * cypF C ≤ (∏ q ∈ E, cwlB q) *
      (∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q) := by
  obtain ⟨small, _, _, free⟩ := cyp_split_free D hb closed eq
  have step := cyp_joint D large ha closed Subset.rfl
  have le : (∏ q ∈ cypKeys n S a, cwlB q) ≤ ∏ q ∈ E, cwlB q :=
    prod_le_prod_of_subset_of_le_one sub (fun _ _ => (cwl_unit _).1.le)
      (fun _ _ _ => (cwl_unit _).2)
  rw [cypKeys, prod_image (cyp_inj D large ha)] at le
  have basic := step.trans (mul_le_mul_of_nonneg_right le
    (prod_nonneg fun _ h => (cti_factor_pos true (cyp_right D closed h).1.one_lt).le))
  have pos := cyp_factors small
  apply le_trans (mul_le_mul basic free (pos.1.le.trans pos.2) ((cwl_base_pos S a).le.trans basic))
  rw [mul_assoc]
  unfold ctoFree ctoPaid
  rw [prod_filter_mul_prod_filter_not]

/-- The binary ratio also bounds the room left for outside paid terminals.
The baseline is charged only against the chosen binary flags and the outside. -/
theorem cyp_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cypFixed S a b * csmRatio m (aubOdd S T) * cypF C ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  let r := csmRatio m (aubOdd S T)
  let P := arnRatio (anchorForest n S)
  let Z := ∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q
  let B := ∏ q ∈ E, cwlB q
  let G := ctiL true ^ csmD b * (cypTail * cinPair b)
  have base : cwlBase S a * cypF C ≤ B * Z :=
    cyp_flag D large ha hb (cyp_closed D hb roots) eq sub
  have rp : 0 ≤ r := by unfold r csmRatio; positivity
  have gp : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (cyp_nonneg b)
  have bp : 0 ≤ B := prod_nonneg fun _ _ => (cwl_unit _).1.le
  have bound : G * (P * Z) ≤ cwlBound m a := by
    unfold G
    rw [mul_assoc]
    apply cyp_complete D large cost ha hb roots (cti_rate true)
    rw [mul_left_comm (ctiL true ^ _)]
    exact mul_le_mul_of_nonneg_left (cti_weight true D (cyp_closed D hb roots))
      (prod_nonneg fun _ _ => by positivity)
  calc
    cypFixed S a b * r * cypF C = G * (cwlBase S a * cypF C * r) := by unfold cypFixed G; ring
    _ ≤ G * ((B * Z) * P) := mul_le_mul_of_nonneg_left
      (mul_le_mul base (cyp_binary D cost).1 rp (mul_nonneg bp (prod_nonneg fun _ h =>
        (cti_factor_pos true (ced_spec D (csm_sub D b L (mem_filter.mp h).1)).1.one_lt).le))) gp
    _ = G * (P * Z) * B := by ring
    _ ≤ cwlBound m a * B := mul_le_mul_of_nonneg_right bound bp

theorem cyp_binary_y {z : ℚ} (D : Data n S)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (nn : 0 ≤ z) (free : ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) * z) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ctoFloor b * (∏ q ∈ cedPaid n S, ctiY false q) ≤ csmRatio m (aubOdd S T) * (1+1/2^30) * z := by
  intro T m
  rw [mul_comm (ctoFloor b)]
  apply le_trans (mul_le_mul_of_nonneg_left free
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D h).1.one_lt).le))
  rw [←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((cti_binary D).trans (cyp_binary D cost).2) nn)
  unfold cedFree cedPaid
  rw [prod_filter_mul_prod_filter_not]

theorem cyp_y (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ctoFloor b * (∏ q ∈ cypKeys n S a, ctiY false q) ≤
      csmRatio m (aubOdd S T) * (1+1/2^30) * cypZ C := by
  intro T m
  obtain ⟨sub, _, free, _⟩ := cyp_split_free D hb (cyp_closed D hb roots) eq
  rw [cypKeys, prod_image (cyp_inj D large ha)]
  apply le_trans _ (cyp_binary_y D cost (cyp_factors sub).1.le free)
  exact mul_le_mul_of_nonneg_left (prod_le_prod
    (fun _ h => (cwl_pos a (cis_left D h).1.one_lt).le)
    (fun _ h => cwl_left D large ha h)) (cto_floor_pos b).le

#print axioms cyp_paid_outside
#print axioms cyp_joint
#print axioms cyp_cost
#print axioms cyp_fixed_nonneg
#print axioms cyp_basic
#print axioms cyp_inj
#print axioms cyp_count
#print axioms cyp_a
#print axioms cyp_flag
#print axioms cyp_r
#print axioms cyp_binary_y
#print axioms cyp_y

end FiveSeedForest
