import CosmosTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

def csmExp (a : Bool) : ℕ := if a then 2 else 6

def csmU (a : Bool) : ℚ :=
  (2/3:ℚ) * (1+1/2^30) * ((1+1/11^csmExp a) * (1+1/17^8)^4)

def csmRatio (m M : ℕ) : ℚ := 2 * (2:ℚ)^m / (3*M)

theorem csm_dyadic (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 9) :
    1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^30 := by
  have lo : 30 ≤ padicValNat 2 n := by
    have first : 32 ≤ padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 :=
      (csm_window D cost).1
    omega
  have le : (2:ℚ)^30 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) lo
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)

/-- Retain the binary ratio on both sides for the tests after the first cut. -/
theorem csm_binary (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 9) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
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
    mul_le_mul_of_nonneg_left (csm_dyadic D cost) nn⟩

theorem csm_repeated (D : Data n S) (large : 17 ≤ padicValNat 2 n) (lo : csmExp a ≤ n.factorization 11) :
    (∏ s ∈ S, cinGain (crdPower n s)) ≤
      (1+(1:ℚ)/11^csmExp a) * (1+1/17^8)^4 := by
  have shape : 11 ∈ S ∧ (S.erase 11).card = 4 := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have first : cinGain (crdPower n 11) ≤ 1+(1:ℚ)/11^csmExp a := by
    have bound : 11^csmExp a ≤ crdPower n 11 := Nat.pow_le_pow_right (by decide) lo
    simpa only [Nat.cast_ofNat] using cin_upper_gain (p := 11) (by decide) bound
  have rest : (∏ s ∈ S.erase 11, cinGain (crdPower n s)) ≤ (1+(1:ℚ)/17^8)^4 := by
    calc
      _ ≤ ∏ _s ∈ S.erase 11, (1+(1:ℚ)/17^8) := by
        apply prod_le_prod (fun _ _ => by unfold cinGain; positivity)
        intro s sm
        simpa only [Nat.cast_ofNat] using cin_upper_gain (p := 17) (by decide)
          (show 17^8 ≤ crdPower n s from (Nat.pow_le_pow_right (by decide : 0 < 17)
            (by decide : 8 ≤ 256)).trans (csm_height D large sm))
      _ = _ := by rw [prod_const, shape.2]
  rw [←mul_prod_erase S (fun s => cinGain (crdPower n s)) shape.1]
  exact mul_le_mul first rest (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

theorem csm_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) : arnRatio (clvU n S) ≤ csmU a := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have lo : csmExp a ≤ n.factorization 11 := by
    unfold csmExp
    split_ifs with on
    · exact (ha.mp on).ge
    by_cases four : 4 ∣ n.factorization 11
    · exact (by decide : 6 ≤ 512).trans (Nat.le_of_dvd pos (cne_bridge D four))
    have ne := mt ha.mpr on
    have even := cst_even D sm
    omega
  rw [clv_split D, cin_identity D, csmU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (csm_dyadic D cost) (by norm_num))
    (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

#print axioms csm_dyadic
#print axioms csm_binary
#print axioms csm_repeated
#print axioms csm_upper

end FiveSeedForest
