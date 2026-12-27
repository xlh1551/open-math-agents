import Heather41Reserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n k h : ℕ} {S L : Finset ℕ} {a : Bool}

/-- For arbitrary outside prices and rate, keep the entire binary forest.
This comparison also applies when 31 or 61 belongs to that forest. -/
theorem hth_outside {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (lo : csmExp a ≤ n.factorization 11) (pos : 0 < h) (size : k ≤ 2^h)
    (sel : hthChosen n S k h L) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ csmW n S false L, branchCost q) * arnRatio (csmW n S false L)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    l^(5+k) * (hthTail k h * (r*z)) ≤ l^m * csmU a := by
  intro T m r
  let v := ∑ q ∈ csmW n S false L, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (csmW n S false L)
  have nn : 0 ≤ l := zero_le_one.trans rate
  have rp : 0 ≤ r := by unfold r csmRatio; positivity
  have left : r*z ≤ l^v * G := by
    apply le_trans (mul_le_mul_of_nonneg_left bound rp)
    unfold G
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (eut_binary D large).1
      (prod_nonneg fun _ _ => by positivity)) (pow_nonneg nn _)
  have step : l^(v+(5+k)) ≤ l^m := pow_le_pow_right₀ rate (hth_budget D sel)
  have cmp : hthTail k h * G ≤ csmU a := hth_compare D large lo pos sel
  calc
    l^(5+k) * (hthTail k h * (r*z)) ≤ l^(5+k) * (hthTail k h * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left left (hth_nonneg size)) (pow_nonneg nn _)
    _ = l^(v+(5+k)) * (hthTail k h * G) := by rw [pow_add]; ring
    _ ≤ l^(v+(5+k)) * csmU a := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * csmU a := mul_le_mul_of_nonneg_right step (by unfold csmU; positivity)

theorem hth_six (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) : csmExp false ≤ n.factorization 11 := by
  have sm : 11 ∈ S := by rw [shape]; decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  exact (by decide : csmExp false ≤ 2048).trans (Nat.le_of_dvd pos (elc_complete D large shape))

/-- Support 41 with cost at most thirteen has a simultaneous reserve of
fifteen, tail loss 10/2^20 and the usual binary comparison. -/
theorem hth_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let r := csmRatio m (aubOdd S T)
    ∃ L, hthChosen n S 10 20 L ∧ chrClosed n S (csmW n S false L) ∧
      Disjoint (anchorForest n S) (csmW n S false L) ∧
      (∑ q ∈ csmW n S false L, branchCost q) + 15 ≤ m ∧
      arnRatio (anchorForest n S) ≤ r * (1+1/2^30) ∧
      ∀ l z : ℚ, 1 ≤ l → z ≤ l^(∑ q ∈ csmW n S false L, branchCost q) *
        arnRatio (csmW n S false L) →
        l^15 * (hthTail 10 20 * (r*z)) ≤ l^m * csmU false := by
  intro T m r
  obtain ⟨L, sel⟩ := hth_select (hbe_complete D large shape cost)
  exact ⟨L, sel, hth_closed D sel, csm_disjoint n S false L,
    hth_budget D sel, (eut_binary D large).2, fun _ _ rate bound =>
      hth_outside D large (hth_six D large shape) (by decide) (by decide) sel rate bound⟩

#print axioms hth_outside
#print axioms hth_six
#print axioms hth_complete

end FiveSeedForest
