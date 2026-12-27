import CynaraGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S L C E V : Finset ℕ} {a b : Bool}

theorem cyn_paid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L)) (h : q ∈ ctoPaid n S b L) :
    cwlB (cwlKey a q) ≤ cynPrice q := by
  have step := cyp_paid_outside D large ha closed h
  unfold cynPrice
  split
  · exact step
  exact le_min (cwl_unit _).2 step

theorem cyn_free (D : Data n S) (closed : chrClosed n S (csmW n S b L))
    (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    cypF C ≤ ∏ q ∈ ctoFree n S b L, cynPrice q := by
  have sub : C ⊆ ctoFree n S b L := by rw [eq]; exact inter_subset_left
  have small : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  have rest : 1 ≤ ∏ q ∈ ctoFree n S b L \ C, cynPrice q := by
    apply one_le_prod
    intro q qm
    obtain ⟨h, miss⟩ := mem_sdiff.mp qm
    have late : q ∉ ({7,31,127} : Finset ℕ) := by
      rw [eq] at miss
      exact fun m => miss (mem_inter.mpr ⟨h, m⟩)
    rw [cynPrice, if_neg late]
    exact le_min le_rfl (cyp_outside D closed h (by simpa using late))
  have value : cypF C = ∏ q ∈ C, cynPrice q :=
    prod_congr rfl fun _ m => by rw [cyp_small (small m), cynPrice, if_pos (small m)]
  rw [←prod_sdiff sub, ←value]
  have pos := cyp_factors small
  exact le_mul_of_one_le_left (pos.1.le.trans pos.2) rest

theorem cyn_joint (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L)) (sub : V ⊆ cedPaid n S) :
    cwlBase S a ≤ (∏ q ∈ V, cwlB (cwlKey a q)) *
      (∏ q ∈ ctoPaid n S b L, cynPrice q) := by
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
          (fun _ h => cyn_paid D large ha closed h))
        (prod_nonneg fun _ _ => (cwl_unit _).1.le)

theorem cyn_flag (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (closed : chrClosed n S (csmW n S b L))
    (eq : C = ctoFree n S b L ∩ {7,31,127}) (sub : E ⊆ cypKeys n S a) :
    cwlBase S a * cypF C ≤ (∏ q ∈ E, cwlB q) *
      (∏ q ∈ arn_terminals (csmW n S b L), cynPrice q) := by
  have small : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  have free := cyn_free D closed eq
  have step := cyn_joint D large ha closed Subset.rfl
  have le : (∏ q ∈ cypKeys n S a, cwlB q) ≤ ∏ q ∈ E, cwlB q :=
    prod_le_prod_of_subset_of_le_one sub (fun _ _ => (cwl_unit _).1.le)
      (fun _ _ _ => (cwl_unit _).2)
  rw [cypKeys, prod_image (cyp_inj D large ha)] at le
  have basic := step.trans (mul_le_mul_of_nonneg_right le
    (prod_nonneg fun _ h => (cyn_price_pos (cyp_right D closed h).1.one_lt).le))
  have pos := cyp_factors small
  apply le_trans (mul_le_mul basic free (pos.1.le.trans pos.2) ((cwl_base_pos S a).le.trans basic))
  rw [mul_assoc]
  unfold ctoFree ctoPaid
  rw [prod_filter_mul_prod_filter_not]

def cynFixed (S : Finset ℕ) (a b : Bool) (m : ℕ) : ℚ := cypdFixed S a b * cynGain m

theorem cyn_fixed_nonneg (S : Finset ℕ) (a b : Bool) (m : ℕ) : 0 ≤ cynFixed S a b m := by
  apply mul_nonneg (cypd_fixed_nonneg S a b)
  unfold cynGain
  split <;> norm_num

/-- Any certified lower bound on the product of bonuses may be used here.
The exact binary ratio is retained. -/
theorem cyn_compare {d : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) (gain : d ≤ ∏ p ∈ csmW n S b L, cynBonus p) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cypdFixed S a b * d * cypF C * arnRatio (anchorForest n S) ≤
      cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro m
  let W := csmW n S b L
  let P := arnRatio (anchorForest n S)
  let Z := ∏ q ∈ arn_terminals W, cynPrice q
  let R := ∏ p ∈ W, cynBonus p
  let B := ∏ q ∈ E, cwlB q
  let G := ctiL true ^ csmD b * (cypdTail * cinPair b)
  have closed := cyp_closed D hb roots.1
  have base : cwlBase S a * cypF C ≤ B * Z := cyn_flag D large ha closed eq sub
  have pp : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  have gp : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (cypd_nonneg b)
  have bp : 0 ≤ B := prod_nonneg fun _ _ => (cwl_unit _).1.le
  have rp : 0 ≤ R := prod_nonneg fun p _ => zero_le_one.trans (cyn_bonus p)
  have fp := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  have nn := mul_nonneg (cwl_base_pos S a).le (fp.1.le.trans fp.2)
  have bound : G * (P * (R * Z)) ≤ cwlBound m a := by
    unfold G
    rw [mul_assoc]
    apply cypd_complete D large ha hb roots (cti_rate true)
    rw [mul_left_comm (ctiL true ^ _)]
    exact mul_le_mul_of_nonneg_left (cyn_weight D closed) pp
  calc
    _ = G * (P * (d * (cwlBase S a * cypF C))) := by unfold cypdFixed G P; ring
    _ ≤ G * (P * (R * (B * Z))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul gain base nn rp) pp) gp
    _ = G * (P * (R * Z)) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound bp

theorem cyn_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127})
    (sub : E ⊆ cypKeys n S a) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cynFixed S a b m * csmRatio m (aubOdd S T) * cypF C ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  have gain := cyn_gain D large (same ▸ ha) hb roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (cypd_binary D large).1
    (mul_nonneg (cyn_fixed_nonneg S a b m) (pos.1.le.trans pos.2))).trans
      (cyn_compare D large ha hb roots eq sub gain)

theorem cyn_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    ctoFloor b * ((∏ q ∈ cypKeys n S a, cwlB q) * (∏ q ∈ cypKeys n S a, cwlA q)) ≤
      arnRatio (anchorForest n S) * cypZ C := by
  obtain ⟨sub, _, free, _⟩ := cyp_split_free D hb (cyp_closed D hb roots.1) eq
  have step : (∏ q ∈ cypKeys n S a, cwlB q) * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      ∏ q ∈ cedPaid n S, ctiY false q := by
    rw [cypKeys, prod_image (cyp_inj D large ha), prod_image (cyp_inj D large ha),
      ←prod_mul_distrib]
    exact prod_le_prod (fun _ h => mul_nonneg (cwl_unit _).1.le
      (cwl_a_pos a (cis_left D h).1.one_lt).le) (fun _ h => cwl_binary D large ha h)
  apply le_trans (mul_le_mul_of_nonneg_left step (cto_floor_pos b).le)
  rw [mul_comm (ctoFloor b)]
  apply le_trans (mul_le_mul_of_nonneg_left free
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D h).1.one_lt).le))
  rw [←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (cti_binary D) (cyp_factors sub).1.le)
  unfold cedFree cedPaid
  rw [prod_filter_mul_prod_filter_not]

theorem cyn_a (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (same : a = b) (roots : cypdRoots n S b L) (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cynFixed S a b m * ctoFloor b * cypF C * (∏ q ∈ cypKeys n S a, cwlA q) ≤
      cwlBound m a * cypZ C := by
  intro m
  let B := ∏ q ∈ cypKeys n S a, cwlB q
  let A := ∏ q ∈ cypKeys n S a, cwlA q
  let P := arnRatio (anchorForest n S)
  let F := cynFixed S a b m
  have bp : 0 < B := prod_pos fun _ _ => (cwl_unit _).1
  have gain := cyn_gain D large (same ▸ ha) hb roots
  have pos := cyp_factors (show C ⊆ {7,31,127} by rw [eq]; exact inter_subset_right)
  have bound : F * cypF C * P ≤ cwlBound m a * B :=
    cyn_compare D large ha hb roots eq Subset.rfl gain
  apply (mul_le_mul_iff_left₀ bp).mp
  change F * ctoFloor b * cypF C * A * B ≤ _
  calc
    _ = F * cypF C * (ctoFloor b * (B * A)) := by ring
    _ ≤ F * cypF C * (P * cypZ C) := mul_le_mul_of_nonneg_left (cyn_binary D large ha hb roots eq)
      (mul_nonneg (cyn_fixed_nonneg S a b m) (pos.1.le.trans pos.2))
    _ = F * cypF C * P * cypZ C := (mul_assoc _ _ _).symm
    _ ≤ cwlBound m a * B * cypZ C := mul_le_mul_of_nonneg_right bound pos.1.le
    _ = _ := mul_right_comm _ _ _

#print axioms cyn_paid
#print axioms cyn_free
#print axioms cyn_joint
#print axioms cyn_flag
#print axioms cyn_fixed_nonneg
#print axioms cyn_compare
#print axioms cyn_r
#print axioms cyn_binary
#print axioms cyn_a

end FiveSeedForest
