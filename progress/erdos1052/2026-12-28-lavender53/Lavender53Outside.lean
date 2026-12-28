import Lavender53Closed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

variable {n k h M : ℕ} {S L : Finset ℕ} {b : Bool}

theorem lvd_keep (sel : hthChosen n S k h L) (six : 6 ≤ h) (b : Bool) :
    L ⊆ kdnOutside n S b := by
  intro p pm
  have ge : 2^6 ≤ p := (Nat.pow_le_pow_right Nat.zero_lt_two six).trans
    (mem_filter.mp (sel.2.2 pm)).2
  refine mem_sdiff.mpr ⟨sel.1.1 pm, ?_⟩
  have tiny : ∀ q ∈ clvDrop b, q < 2^6 := by cases b <;> decide
  exact fun hit => (tiny p hit).not_ge ge

theorem lvd_rest (sel : hthChosen n S k h L) (six : 6 ≤ h) (b : Bool) :
    kdnOutside n S b \ csmW n S b L = L := by
  rw [lvd_split]
  ext p
  have : p ∈ L → p ∈ kdnOutside n S b := fun pm => lvd_keep sel six b pm
  simp only [mem_sdiff]
  tauto

theorem lvd_budget (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sel : hthChosen n S k h L) (six : 6 ≤ h) :
    (∑ q ∈ csmW n S b L, branchCost q) + (5+k+(if b then 6 else 0)) ≤ kdnM n S := by
  have sub : csmW n S b L ⊆ kdnOutside n S b := by rw [lvd_split]; exact sdiff_subset
  have pay := kdn_budget D hb sub
  rw [lvd_rest sel six b, sel.2.1] at pay
  omega

/-- Restore the pair at 31 and 61 in the low case and retain the
binary ratio in the comparison. The remaining correction at 11 is exact. -/
theorem lvd_scale (mp : 0 < M) (m : ℕ) (b : Bool) :
    cinPair b * csmRatio m M * ecpU b m M =
      (2/3:ℚ) * (if b then 122/121 else 1) := by
  cases b <;> norm_num [cinPair, csmRatio, ecpU] <;> field_simp
  ring

theorem lvd_compare (mp : 0 < M) (m : ℕ) (b : Bool) :
    cinPair b * csmRatio m M * (ecpU b m M * (1+1/2^500)) ≤ csmU b := by
  rw [←mul_assoc, lvd_scale mp]
  cases b <;> decide +kernel

theorem lvd_price {a z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sel : hthChosen n S k h L) (six : 6 ≤ h) (size : k ≤ 2^h)
    (rate : 1 ≤ a)
    (bound : z ≤ a^(∑ q ∈ csmW n S b L, branchCost q) * arnRatio (csmW n S b L)) :
    let r := csmRatio (kdnM n S) (aubOdd S (sourceForest n S 2))
    a^(5+k+(if b then 6 else 0)) * (hthTail k h * cinPair b * (r*z)) ≤
      a^(kdnM n S) * csmU b := by
  intro r
  let W := csmW n S b L
  let v := ∑ q ∈ W, branchCost q
  let t := 5+k+(if b then 6 else 0)
  let U := kdnU n S b
  let A := U*(1+1/2^500)
  have sub : csmW n S b L ⊆ kdnOutside n S b := by rw [lvd_split]; exact sdiff_subset
  have upper := (kdn_interval D large ha hb sub).2
  rw [lvd_rest sel six b] at upper
  have nn : 0 ≤ a := zero_le_one.trans rate
  have rn : 0 ≤ r := by unfold r csmRatio; positivity
  have cn : 0 ≤ cinPair b := by cases b <;> norm_num [cinPair]
  have wn : 0 ≤ arnRatio W := prod_nonneg fun _ _ => by positivity
  have weight : hthTail k h * z ≤ a^v * A := calc
    _ ≤ hthTail k h * (a^v * arnRatio W) :=
      mul_le_mul_of_nonneg_left bound (hth_nonneg size)
    _ ≤ arnRatio L * (a^v * arnRatio W) := mul_le_mul_of_nonneg_right
      (hth_far D (by omega) sel) (mul_nonneg (pow_nonneg nn _) wn)
    _ = a^v * (arnRatio W * arnRatio L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (pow_nonneg nn _)
  have mp : 0 < aubOdd S (sourceForest n S 2) :=
    lt_of_lt_of_le (by positivity) (crs_limits D _).1
  have cmp : cinPair b * r * A ≤ csmU b := lvd_compare mp _ b
  have room : v+t ≤ kdnM n S := lvd_budget D hb sel six
  have un : 0 ≤ csmU b := by unfold csmU; positivity
  calc
    _ = (a^t * (cinPair b * r)) * (hthTail k h * z) := by unfold t; ring
    _ ≤ (a^t * (cinPair b * r)) * (a^v * A) :=
      mul_le_mul_of_nonneg_left weight (mul_nonneg (pow_nonneg nn _) (mul_nonneg cn rn))
    _ = a^(v+t) * (cinPair b * r * A) := by rw [pow_add]; ring
    _ ≤ a^(v+t) * csmU b := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate room) un

/-- Simultaneous inputs for the two price tables at cost at most twelve.
The eleven largest ordinary primes each exceed the small graph cutoff. -/
theorem lvd_outside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let m := kdnM n S
    let r := csmRatio m (aubOdd S (sourceForest n S 2))
    ∃ L, hthChosen n S 11 23 L ∧ chrClosed n S (csmW n S b L) ∧
      Disjoint (anchorForest n S) (csmW n S b L) ∧
      (∑ q ∈ csmW n S b L, branchCost q) + (if b then 22 else 16) ≤ m ∧
      arnRatio (anchorForest n S) ≤ r * (1+1/2^30) ∧
      ∀ a z : ℚ, 1 ≤ a → z ≤ a^(∑ q ∈ csmW n S b L, branchCost q) *
        arnRatio (csmW n S b L) →
        a^(if b then 22 else 16) * (hthTail 11 23 * cinPair b * (r*z)) ≤ a^m * csmU b := by
  intro m r
  have hb := kdn_branch D large shape (cost.trans (by decide : 12 ≤ 22)) ha
  obtain ⟨L, sel⟩ := hth_select (kdn_twelve D large shape cost).2.1
  have reserve : (if b then 22 else 16) = 5+11+(if b then 6 else 0) := by cases b <;> decide
  rw [reserve]
  exact ⟨L, sel, lvd_top D ha hb sel.1, csm_disjoint n S b L, lvd_budget D hb sel (by decide),
    (eut_binary D large).2, fun _ _ rate bound =>
      lvd_price D large ha hb sel (by decide) (by decide) rate bound⟩

#print axioms lvd_keep
#print axioms lvd_rest
#print axioms lvd_budget
#print axioms lvd_scale
#print axioms lvd_compare
#print axioms lvd_price
#print axioms lvd_outside

end FiveSeedForest
