import ElecampaneComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S W : Finset ℕ} {i a b : Bool}

/-- The switches select support 41, exponent two, and the forced pair
at 31 and 61, respectively. -/
def eldMode (i a b : Bool) : Prop := (i = true → b = false) ∧ (a = true → b = true)

theorem eld_mode (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels (if i then 41 else 53))
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) : eldMode i a b := by
  constructor
  · intro on
    have four := elc_four D large (by simpa [on] using e)
    exact Bool.eq_false_iff.mpr (fun h => hb.mp h four)
  intro on
  exact hb.mpr (by rw [ha.mp on]; decide)

theorem eld_split (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    chrClosed n S (clvV n S b) ∧
      arnRatio (clvU n S) = cinPair b * arnRatio (clvV n S b) := by
  cases b with
  | true => exact ⟨elc_closed D (hb.mp rfl), elc_pair D (hb.mp rfl)⟩
  | false => simp [clvV, clvDrop, cinPair, clv_full]

theorem eld_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    arnRatio (clvU n S) ≤ elcU a := by
  by_cases four : 4 ∣ n.factorization 11
  · have sm : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have pm := (mem_sdiff.mp (crd_cover D sm)).1
    have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
      D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have lo : csmExp a ≤ n.factorization 11 :=
      (show csmExp a ≤ 512 by cases a <;> decide).trans (Nat.le_of_dvd pos (cne_bridge D four))
    have le : (2:ℚ)^17 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) large
    have dyadic : 1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^17 :=
      add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)
    rw [clv_split D, cin_identity D, elcU]
    exact mul_le_mul (mul_le_mul_of_nonneg_left dyadic (by norm_num))
      (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
      (by positivity)
  exact elc_upper D large four ha

def eldCredit (a : Bool) (p : ℕ) : ℚ := if a = true ∧ p = 373 then 1999/2000 else 1

def eldPrice (a : Bool) (p x : ℕ) : ℚ := if x = p then eldCredit a p else ctiY false x

theorem eld_credit (a : Bool) (p : ℕ) : 0 < eldCredit a p ∧ eldCredit a p ≤ 1 := by
  unfold eldCredit
  split <;> norm_num

theorem eld_unit (a : Bool) (p : ℕ) (h : 1 < q) :
    0 < eldPrice a p q ∧ eldPrice a p q ≤ 1 := by
  unfold eldPrice
  split
  · exact eld_credit a p
  exact ⟨cti_y_pos false h, cti_y_le false q⟩

/-- A surrogate other than 373 costs at least 1999/2000. This allows
the comparison to force the presence of the actual prime 373. -/
theorem eld_other (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (qm : q ∈ clvU n S)
    (el : cisEligible S q) (ne : q ≠ 43) (away : q ≠ 373) (dv : 11 ∣ q+1) :
    (1999:ℚ)/2000 ≤ ctiY false q := by
  rcases cto_hit D el with mem|big
  · have small : ∀ r ∈ ctoList, r ≠ 43 → r ≠ 373 → 11 ∣ r+1 → ¬11^2 ∣ r+1 →
        (1999:ℚ)/2000 ≤ ctiY false r := by decide +kernel
    exact small _ (List.mem_toFinset.mp (cto_list S mem)) ne away dv (clv_eleven D large eq qm ne)
  exact (by norm_num : (1999:ℚ)/2000 ≤ 1-2*((1:ℚ)/32768)).trans (cwl_far big)

theorem eld_price (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (C : chrClosed n S W)
    (leaf : q ∈ arn_terminals W) (ne : q ≠ p) :
    eldPrice a p (cwlKey a q) ≤ ctiY false q := by
  have qm := C.1 (mem_filter.mp leaf).1
  by_cases dv : 11 ∣ q+1
  · have sm : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have el := cis_eligible D C leaf ⟨11,sm,dv⟩
    unfold eldPrice
    split_ifs with hit
    · unfold cwlKey at hit
      split_ifs at hit with test
      · subst p
        rw [eldCredit, if_pos ⟨test.1, rfl⟩]
        exact eld_other D large (ha.mp test.1) qm el test.2.1 ne dv
      exact (ne hit).elim
    exact (cwl_surrogate D large ha qm el).1
  simp [eldPrice, cwlKey, dv, ne]

#print axioms eld_mode
#print axioms eld_split
#print axioms eld_upper
#print axioms eld_credit
#print axioms eld_unit
#print axioms eld_other
#print axioms eld_price

end FiveSeedForest
