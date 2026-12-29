import Viscaria53Attach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p : ℕ} {S : Finset ℕ}

/-- A proper divisor p at least 163 forces one of seventeen
normalized residual searches. No primality assumption on p is needed. -/
theorem vsa_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pd : p ∣ padicValNat 2 n) (big : 163 ≤ p) (lt : p < padicValNat 2 n) :
    ∃ r ∈ vsaRows, vsaLive n S r := by
  let e := padicValNat 2 n
  let K := arnForest n S p
  let H := anchorForest n S
  let L := lotChosen n S
  let x := valState n S p
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  obtain ⟨b, sel, ready, step⟩ := val_complete D large cost at60
  have xm : x ∈ vrbAllowed b := vrb_member (ready p pd (by omega))
  have ym := vrb_member (ready e (dvd_refl _) (by unfold e; omega))
  have strict := step p e (dvd_refl _) (by omega) lt pd
  have rank := (vrb_rank b x xm).2.2 _ ym strict
  obtain ⟨fits, row, hit, choice⟩ := vsa_table b x xm (rank.trans_le (vrb_rank b _ ym).2.1)
  obtain ⟨sub, first, second, _, _, _, _, ratio, bal⟩ := tus_complete D shape pd
  obtain ⟨left, right⟩ := vlt_split D shape sub first second vector sel
  have low : fmtRatio tmxH50.1 ≤ arnRatio H := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).1
  have upper := vsa_binary D shape vector (by omega)
  obtain ⟨floor, vp⟩ := urt_ratios sub (urt_global.1.trans_le low)
  have mass : (vsaMass x:ℚ) = 3 * aubOdd S K := by
    change ((3 * ((∏ s ∈ valZ L K, s) * aubOdd (crlLabels 53) (K ∩ L)) : ℕ) : ℚ) = _
    rw [shape, val_odd (ulm_cap b vector sel) sub, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨lo, hi⟩ := vsa_power (by omega : 55 ≤ p) (urt_mass D floor) bal
  have tp : 0 < vsaT x ∧ vsaT x ≤ arnRatio K ∧ arnRatio K ≤ vsaT x * vsaDelta := by
    apply vsa_center (i := p-charge K 2) fits floor (arn_upper _)
    · rw [mass]
      exact lo
    rw [mass]
    exact hi
  refine ⟨row, hit, ?_⟩
  rcases choice with take | take
  · have bound := div_le_self tp.1.le vsa_positive.2
    exact vsa_attach left rfl take tp.1 (bound.trans tp.2.1) tp.2.2
  have other := vsa_other tp.1 vp tp.2.1 tp.2.2 (low.trans_eq ratio.symm) (ratio.le.trans upper)
  have pos := (by norm_num : (0:ℚ) < 2/3).trans urt_global.1
  rw [←sel] at take
  exact vsa_attach right (tus_residual n S K) take (div_pos pos tp.1) other.1 other.2

/-- A proof that the seventeen searches are impossible would force
the binary exponent itself to be prime at index sixty. -/
theorem vsa_prime (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (no : ∀ r ∈ vsaRows, ¬vsaLive n S r) :
    (padicValNat 2 n).Prime ∧ 163 ≤ padicValNat 2 n ∧ padicValNat 2 n % 6 = 1 := by
  obtain ⟨p, pr, big, res, eq | eq⟩ := vla_complete D large cost at60
  · rw [eq]
    exact ⟨pr,big,res⟩
  have pd : p ∣ padicValNat 2 n := by rw [eq]; exact dvd_pow_self _ (by decide)
  have lt : p < padicValNat 2 n := by
    rw [eq]
    simpa only [pow_one] using Nat.pow_lt_pow_right pr.one_lt (by decide : 1 < 2)
  obtain ⟨r, rm, live⟩ := vsa_complete D large cost at60 pd big lt
  exact (no r rm live).elim

#print axioms vsa_complete
#print axioms vsa_prime

end FiveSeedForest
