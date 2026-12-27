import CinerariaTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a b : Bool}

/-- Use the binary factor at 7, reserving the excess to account for the
possible exception at 17. This removes that flag from the final inequality. -/
def cinFactor (q : ℕ) : ℚ := if q = 7 then chrY false 7 else chrFactor true q

theorem cin_pos (h : 1 < q) : 0 < cinFactor q := by
  unfold cinFactor
  split
  · exact chr_y_pos false (by decide)
  exact chr_factor_pos true h

theorem cin_le (q : ℕ) : cinFactor q ≤ chrFactor true q := by
  unfold cinFactor
  split_ifs with h
  · subst q
    exact (le_mul_of_one_le_left (chr_y_pos false (by decide : 1 < 7)).le
      (one_le_pow₀ (chr_rate true))).trans chr_seven
  exact le_rfl

theorem cin_credit (D : Data n S) (a : Bool)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    let L := arn_terminals (cinW n S a)
    chrL true ^ (if b then 2 else 0) * (∏ q ∈ L, cinFactor q) ≤
      ∏ q ∈ L, chrFactor true q := by
  intro L
  have pr (q : ℕ) (qm : q ∈ L) : 1 < q :=
    (ced_spec D (cin_sub D a (mem_filter.mp qm).1)).1.one_lt
  by_cases on : b = true
  · have hit : 7 ∈ L := cin_seven D a (hb.mp on)
    have pos (q : ℕ) (qm : q ∈ L.erase 7) : 0 ≤ cinFactor q :=
      (cin_pos (pr q (mem_of_mem_erase qm))).le
    rw [if_pos on, ←mul_prod_erase L cinFactor hit,
      ←mul_prod_erase L (chrFactor true) hit, ←mul_assoc]
    exact mul_le_mul (by rw [cinFactor, if_pos rfl]; exact chr_seven)
      (prod_le_prod pos (fun q _ => cin_le q)) (prod_nonneg pos)
      (chr_factor_pos true (by decide : 1 < 7)).le
  rw [if_neg on, pow_zero, one_mul]
  exact prod_le_prod (fun _ h => (cin_pos (pr _ h)).le) (fun q _ => cin_le q)

theorem cin_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    let W := cinW n S a
    let P := anchorForest n S
    let X := ∏ q ∈ arn_terminals P, chrY false q
    let Y := ∏ q ∈ arn_terminals W, cinFactor q
    chrL true ^ (if b then 2 else 0) * (cinTail * cinPair a * (X * Y)) ≤
      chrL true ^ (∑ q ∈ W, branchCost q) * cinU a := by
  intro W P X Y
  let Z := ∏ q ∈ arn_terminals W, chrFactor true q
  let w : ℕ := if b then 2 else 0
  let v := ∑ q ∈ W, branchCost q
  let l := chrL true
  let T := cinTail * cinPair a
  have credit : l^w * Y ≤ Z := cin_credit D a hb
  have both : X * Z ≤ l^v * (arnRatio P * arnRatio W) := chr_complete D (cin_closed D ha)
  have pos : 0 ≤ X := prod_nonneg fun _ qm =>
    (chr_y_pos false (ced_spec D (ced_anchor n S (mem_filter.mp qm).1)).1.one_lt).le
  have pp : 0 ≤ arnRatio P := prod_nonneg fun _ _ => by positivity
  have gain : T * arnRatio W ≤ arnRatio (crdOutside n S \ S) := cin_tail D cost ha
  have nn : 0 ≤ l := zero_le_one.trans (chr_rate true)
  calc
    l^w * (T * (X * Y)) = T * (X * (l^w * Y)) := by ring
    _ ≤ T * (l^v * (arnRatio P * arnRatio W)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left credit pos).trans both) (cin_nonneg a)
    _ = l^v * (arnRatio P * (T * arnRatio W)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left gain pp).trans (cin_upper D large ha)) (pow_nonneg nn _)

/-- At cost five, this necessary inequality only uses the 11 flag.
There is no 17 flag and there are no powers with subtracted exponents. -/
theorem cin_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let X := ∏ q ∈ arn_terminals (anchorForest n S), chrY false q
    let Y := ∏ q ∈ arn_terminals (cinW n S a), cinFactor q
    chrL true ^ cinD a * (cinTail * cinPair a * (X * Y)) ≤ chrL true ^ m * cinU a := by
  intro m X Y
  let b := decide (¬8 ∣ n.factorization 17)
  have hb : b = true ↔ ¬8 ∣ n.factorization 17 := decide_eq_true_iff
  let w : ℕ := if b then 2 else 0
  let l := chrL true
  let v := ∑ q ∈ cinW n S a, branchCost q
  let Z := cinTail * cinPair a * (X * Y)
  have bound : v + cinD a ≤ m + w := cin_budget D cost ha hb
  have comp : l^w * Z ≤ l^v * cinU a := cin_compare D large cost ha hb
  have pos : 0 < l := zero_lt_one.trans_le (chr_rate true)
  have cap : 0 ≤ cinU a := by unfold cinU; positivity
  have step : l^(v+cinD a) ≤ l^(m+w) := pow_le_pow_right₀ (chr_rate true) bound
  apply (mul_le_mul_iff_right₀ (pow_pos pos w)).mp
  calc
    l^w * (l^cinD a * Z) = l^cinD a * (l^w * Z) := mul_left_comm _ _ _
    _ ≤ l^cinD a * (l^v * cinU a) := mul_le_mul_of_nonneg_left comp (pow_pos pos _).le
    _ = l^(v+cinD a) * cinU a := by rw [pow_add]; ring
    _ ≤ l^(m+w) * cinU a := mul_le_mul_of_nonneg_right step cap
    _ = l^w * (l^m * cinU a) := by rw [pow_add]; ring

#print axioms cin_pos
#print axioms cin_le
#print axioms cin_credit
#print axioms cin_compare
#print axioms cin_complete

end FiveSeedForest
