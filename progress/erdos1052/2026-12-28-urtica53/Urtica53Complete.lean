import Urtica53Interval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n t z y : ℕ} {S H K : Finset ℕ}

theorem urt_ratios (sub : K ⊆ H) (low : (2:ℚ)/3 < arnRatio H) :
    (2:ℚ)/3 < arnRatio K ∧ 0 < arnRatio (H \ K) := by
  have kn : 0 ≤ arnRatio K := prod_nonneg fun _ _ => by positivity
  have vn : 0 ≤ arnRatio (H \ K) := prod_nonneg fun _ _ => by positivity
  rw [←tus_ratio sub] at low
  exact ⟨low.trans_le (mul_le_of_le_one_left kn (arn_upper _)),
    (show (0:ℚ) < 2/3 by norm_num).trans (low.trans_le (mul_le_of_le_one_right vn (arn_upper _)))⟩

theorem urt_mass (D : Data n S) (low : (2:ℚ)/3 < arnRatio K) :
    2 < (3:ℚ) * aubOdd S K * arnRatio K := by
  have base : 1 ≤ aubOdd S K :=
    (one_le_pow₀ (by decide : (1:ℕ) ≤ 11)).trans (crs_limits D K).1
  have one : (1:ℚ) ≤ aubOdd S K := by exact_mod_cast base
  have rp : 0 ≤ arnRatio K := (by norm_num : (0:ℚ) ≤ 2/3).trans low.le
  calc
    (2:ℚ) < 3 * arnRatio K := by linarith only [low]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) one) rp

/-- A split with a single residual label on each side forces the weight
of the selected subset in the restricted forest to be near a power of two. -/
theorem urt_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (td : t ∣ padicValNat 2 n) (big : 31 ≤ t)
    (sel : lotChosen n S = tlxU.toFinset)
    (pair : (z = 17 ∧ y = 53) ∨ (z = 53 ∧ y = 17))
    (split : ulmSplit (anchorForest n S) tlxU.toFinset (arnForest n S t) z y) :
    let K := arnForest n S t
    charge K 2 < t ∧ urtNear (urtWeight z (K ∩ tlxU.toFinset)) := by
  intro K
  let H := anchorForest n S
  let A := tlxU.toFinset
  let V := H \ K
  let X := K ∩ A
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have low : fmtRatio tmxH50.1 ≤ arnRatio H := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).1
  have high : arnRatio H ≤ fmtRatio tmxH50.1 * (1+1/2^30) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).2
  obtain ⟨sub, _, _, first, second, _, _, rs, bal⟩ := tus_complete D shape td
  have rem := tus_residual n S K
  rw [sel] at first second rem
  change tusBound V (A \ X) at second
  change V ∩ A = A \ X at rem
  rw [←rem] at second
  obtain ⟨zm, ym, coeff⟩ := urt_rates pair
  have left := urt_price split.1 zm first
  have right := urt_price split.2 ym second
  rw [rem] at right
  obtain ⟨km, vp⟩ := urt_ratios sub (urt_global.1.trans_le low)
  have xa : X ⊆ A := inter_subset_right
  have prod : urtP (A \ X) * urtP X = urtP A := prod_sdiff (f := llbY) xa
  change _ ≤ lotTail * urtP A at coeff
  rw [←prod] at coeff
  have rp := zero_lt_one.trans_le (llp_rate z)
  have tp := zero_lt_one.trans_le (llp_rate y)
  have lower := urt_lower rp tp vp (urt_nonneg xa) (rs.le.trans high) coeff right
  have bound := urt_near big (by positivity : (0:ℚ) ≤ 3 * aubOdd S K)
    rp (urt_mass D km) bal left lower
  have mass : aubOdd S K = z * aubOdd (crlLabels 53) X :=
    (congrArg (fun s => aubOdd s K) shape).trans (urt_odd split.1 zm)
  rw [mass, Nat.cast_mul] at bound
  exact bound

#print axioms urt_ratios
#print axioms urt_mass
#print axioms urt_complete

end FiveSeedForest
