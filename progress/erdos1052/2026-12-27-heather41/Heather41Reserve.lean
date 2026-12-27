import Heather41Select

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n k h : ℕ} {S L : Finset ℕ} {a : Bool}

def hthTail (k h : ℕ) : ℚ := 1 - (k:ℚ)/2^h

theorem hth_nonneg (size : k ≤ 2^h) : 0 ≤ hthTail k h := by
  apply sub_nonneg.mpr
  apply (div_le_one (by positivity : (0:ℚ) < 2^h)).mpr
  exact_mod_cast size

theorem hth_far (D : Data n S) (pos : 0 < h) (sel : hthChosen n S k h L) :
    hthTail k h ≤ arnRatio L := by
  have high (q : ℕ) (qm : q ∈ L) : 2^h < q := by
    obtain ⟨po, out⟩ := mem_sdiff.mp (sel.1.1 qm)
    have res := (crl_plain D po out).2.2
    have le := (mem_filter.mp (sel.2.2 qm)).2
    have ev : 2 ∣ 2^h := dvd_pow_self 2 pos.ne'
    omega
  have price (q : ℕ) (qm : q ∈ L) : arn_weight q ≤ 1/(2:ℚ)^h := by
    have lo : (2:ℚ)^h+1 ≤ q := by exact_mod_cast (show 2^h+1 ≤ q from high q qm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have bound : (∑ q ∈ L, arn_weight q) ≤ (k:ℚ)/2^h := by
    apply (sum_le_sum price).trans
    rw [sum_const, sel.2.1, nsmul_eq_mul, ←mul_div_assoc, mul_one]
  have lo : 1 ≤ 2^h := Nat.two_pow_pos _
  have deficit := arn_deficit L (fun q qm => lo.trans_lt (high q qm))
  unfold hthTail arnRatio
  linarith only [deficit, bound]

theorem hth_tail (D : Data n S) (pos : 0 < h) (sel : hthChosen n S k h L) :
    hthTail k h * arnRatio (csmW n S false L) ≤ arnRatio (crdOutside n S \ S) := by
  have split : arnRatio (csmW n S false L) * arnRatio L =
      arnRatio (crdOutside n S \ S) := by
    rw [hth_set]
    exact prod_sdiff sel.1.1
  rw [←split, mul_comm (hthTail k h)]
  exact mul_le_mul_of_nonneg_left (hth_far D pos sel) (prod_nonneg fun _ _ => by positivity)

theorem hth_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (lo : csmExp a ≤ n.factorization 11) (pos : 0 < h) (sel : hthChosen n S k h L) :
    hthTail k h * (arnRatio (anchorForest n S) * arnRatio (csmW n S false L)) ≤
      csmU a := by
  have upper : arnRatio (clvU n S) ≤ csmU a := by
    rw [clv_split D, cin_identity D, csmU]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (eut_dyadic D large) (by norm_num))
      (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
      (by positivity)
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hth_tail D pos sel)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

#print axioms hth_nonneg
#print axioms hth_far
#print axioms hth_tail
#print axioms hth_compare

end FiveSeedForest
