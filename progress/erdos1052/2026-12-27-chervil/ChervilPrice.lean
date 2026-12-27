import ChervilIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- The leading strict inequality needs no lower bound on the exponent of two.
theorem chv_lower (D : Data n S) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    let M := aubOdd S T
    2 * 2^m < 3 * M := by
  intro T m M
  let e := padicValNat 2 n
  let R := arnRatio (anchorForest n S)
  have le : R ≤ 1 := arn_upper _
  have eq : (3:ℚ) * M * R * 2^e = 2 * 2^m * (2^e+1) := chv_identity D
  have strict : (2:ℚ) * 2^m < 3 * M := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (2:ℚ)^e by positivity)).mp
    calc
      _ < (2:ℚ) * 2^m * (2^e+1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = 3 * M * R * 2^e := eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) le)
        (by positivity)
  exact_mod_cast strict

theorem chv_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    {seven thirtyOne : Bool} (h7 : seven = true → 7 ∈ crdOutside n S)
    (h31 : thirtyOne = true → 31 ∈ crdOutside n S) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    let M := aubOdd S T
    let W := ctrFloor seven thirtyOne * (∏ s ∈ S, ctrFactor s (charge T s))
    (3:ℚ) * M * W * 2^17 ≤ 2 * 2^m * (2^17+1) := by
  intro T m M W
  let e := padicValNat 2 n
  let R := arnRatio (anchorForest n S)
  have le : W ≤ R := ctr_selected D h7 h31
  have eq : (3:ℚ) * M * R * 2^e = 2 * 2^m * (2^e+1) := chv_identity D
  have bound : (2:ℚ)^17 ≤ 2^e := pow_le_pow_right₀ (by norm_num) large
  have step : ((2:ℚ)^e+1) * 2^17 ≤ (2^17+1) * 2^e := by linarith only [bound]
  apply (mul_le_mul_iff_left₀ (show 0 < (2:ℚ)^e by positivity)).mp
  calc
    _ ≤ (3:ℚ) * M * R * 2^17 * 2^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left le (by positivity)) (by positivity)) (by positivity)
    _ = 2 * 2^m * ((2^e+1) * 2^17) := by rw [mul_right_comm, eq, mul_assoc (2 * 2^m)]
    _ ≤ 2 * 2^m * ((2^17+1) * 2^e) := mul_le_mul_of_nonneg_left step (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem chv_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 25 := by
  let T := sourceForest n S 2
  let m := padicValNat 2 n + 1 - charge T 2
  have lim := (crs_limits D (sourceForest n S 2)).2
  rw [cost] at lim
  have lt : 2 * 2^m < 2 * 2^26 :=
    (chv_lower D).trans_le ((Nat.mul_le_mul_left 3 lim).trans (by decide : 3 * 79^4 ≤ 2 * 2^26))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (Nat.lt_of_mul_lt_mul_left lt))

theorem chv_index (D : Data n S) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    let M := aubOdd S T
    m = Nat.log2 M + 1 := by
  intro T m M
  obtain ⟨lo, hi⟩ : M < 2^m ∧ 2^m < 2*M := crs_price D
  have nz : M ≠ 0 := by omega
  have up : Nat.log2 M < m := lt_of_not_ge fun h => lo.not_ge ((Nat.le_log2 nz).mp h)
  have low : m < Nat.log2 M+2 := by
    have cut : M < 2^(Nat.log2 M+1) := lt_of_not_ge fun h =>
      (Nat.lt_succ_self _).not_ge ((Nat.le_log2 nz).mpr h)
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    rw [pow_succ' 2 (Nat.log2 M+1)]
    exact hi.trans (Nat.mul_lt_mul_of_pos_left cut (by decide))
  omega

#print axioms chv_lower
#print axioms chv_upper
#print axioms chv_cap
#print axioms chv_index

end FiveSeedForest
