import EutremaReserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S L : Finset ℕ}

theorem eut_dyadic (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^30 := by
  have lo : 30 ≤ padicValNat 2 n := by
    have bound := eys_complete D large
    omega
  have le : (2:ℚ)^30 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) lo
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)

/-- Both sides of the binary comparison, independently of the cost. -/
theorem eut_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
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
    mul_le_mul_of_nonneg_left (eut_dyadic D large) nn⟩

theorem eut_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) :
    eutTail * cinPair true * (arnRatio (anchorForest n S) * arnRatio (csmW n S true L)) ≤
      csmU false := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have six : csmExp false ≤ n.factorization 11 := by
    have even := cst_even D sm
    change 6 ≤ n.factorization 11
    omega
  have upper : arnRatio (clvU n S) ≤ csmU false := by
    rw [clv_split D, cin_identity D, csmU]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (eut_dyadic D large) (by norm_num))
      (csm_repeated D large six) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
      (by positivity)
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (eut_tail D miss sel)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

/-- A weighted outside lower bound yields the inequality used by the
finite screen. The rate and all subsequent price tables are arbitrary. -/
theorem eut_outside {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11)
    (sel : eutChosen n S L) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ csmW n S true L, branchCost q) * arnRatio (csmW n S true L)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    l^21 * (eutTail * cinPair true * (r*z)) ≤ l^m * csmU false := by
  intro T m r
  let v := ∑ q ∈ csmW n S true L, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (csmW n S true L)
  let F := eutTail * cinPair true
  have fp : 0 ≤ F := by norm_num [F, eutTail, cinPair]
  have nn : 0 ≤ l := zero_le_one.trans rate
  have rp : 0 ≤ r := by unfold r csmRatio; positivity
  have left : r*z ≤ l^v * G := by
    apply le_trans (mul_le_mul_of_nonneg_left bound rp)
    unfold G
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (eut_binary D large).1
      (prod_nonneg fun _ _ => by positivity)) (pow_nonneg nn _)
  have step : l^(v+21) ≤ l^m := pow_le_pow_right₀ rate (eut_budget D miss sel)
  have cmp : F * G ≤ csmU false := eut_compare D large ne miss sel
  calc
    l^21 * (F * (r*z)) ≤ l^21 * (F * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left left fp) (pow_nonneg nn _)
    _ = l^(v+21) * (F * G) := by rw [pow_add]; ring
    _ ≤ l^(v+21) * csmU false := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * csmU false := mul_le_mul_of_nonneg_right step (by unfold csmU; positivity)

/-- Simultaneous prerequisites for the two forest price comparisons. -/
theorem eut_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22)
    (ne : n.factorization 11 ≠ 2) (miss : ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    ∃ L, eutChosen n S L ∧ chrClosed n S (csmW n S true L) ∧
      Disjoint (anchorForest n S) (csmW n S true L) ∧
      (∑ q ∈ csmW n S true L, branchCost q) + 21 ≤ m ∧
      arnRatio (anchorForest n S) ≤ r * (1+1/2^30) ∧
      ∀ l z : ℚ, 1 ≤ l → z ≤ l^(∑ q ∈ csmW n S true L, branchCost q) *
        arnRatio (csmW n S true L) →
        l^21 * (eutTail * cinPair true * (r*z)) ≤ l^m * csmU false := by
  intro T m r
  obtain ⟨L, sel⟩ := eut_select D large shape cost
  exact ⟨L, sel, eut_closed D miss sel, csm_disjoint n S true L,
    eut_budget D miss sel, (eut_binary D large).2, fun _ _ rate bound =>
      eut_outside D large ne miss sel rate bound⟩

#print axioms eut_dyadic
#print axioms eut_binary
#print axioms eut_compare
#print axioms eut_outside
#print axioms eut_complete

end FiveSeedForest
