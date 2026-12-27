import CentaureaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem chv_seed (D : Data n S) :
    let T := sourceForest n S 2
    let e := padicValNat 2 n
    let j := charge T 2
    let M := aubOdd S T
    ((2:ℚ)^j * M) * arnRatio T = 2^e + 1 := by
  intro T e j M
  have eq : (2^e + 1)*(∏ r ∈ T, (r+1)) = (2^j * M)*(∏ r ∈ T, r) := crd_seed D
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at cast
  unfold arnRatio
  rw [prod_div_distrib, ←mul_div_assoc]
  apply (div_eq_iff (show (∏ r ∈ T, ((r:ℚ)+1)) ≠ 0 from
    (prod_pos fun _ _ => by positivity).ne')).mpr
  exact cast.symm

theorem chv_anchor (D : Data n S) :
    arnRatio (sourceForest n S 2) = 3/4 * arnRatio (anchorForest n S) := by
  have three : 3 ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    apply (arn_start D).base.inside 3 Nat.prime_three
    rw [arn_identity (arn_start D).odd]
    exact dvd_mul_right _ _
  unfold anchorForest arnRatio
  rw [←mul_prod_erase _ (fun r : ℕ => (r:ℚ)/(r+1)) three]
  norm_num

theorem chv_identity (D : Data n S) :
    let T := sourceForest n S 2
    let e := padicValNat 2 n
    let m := e + 1 - charge T 2
    let M := aubOdd S T
    (3:ℚ) * M * arnRatio (anchorForest n S) * 2^e = 2 * 2^m * (2^e+1) := by
  intro T e m M
  let j := charge T 2
  let R := arnRatio (anchorForest n S)
  have count : j + (crdOutside n S).card ≤ e + 1 := crd_count D
  have sum : j + m = e + 1 := by unfold m; change j + (e + 1 - j) = e + 1; omega
  have eq : ((2:ℚ)^j * M) * arnRatio (sourceForest n S 2) = 2^e + 1 := chv_seed D
  rw [chv_anchor D] at eq
  calc
    _ = (2:ℚ)^(e+1) * (3/2 * M * R) := by rw [pow_succ]; unfold R; ring
    _ = 2 * 2^m * ((2^j * M) * (3/4 * R)) := by rw [←sum, pow_add]; ring
    _ = _ := congrArg (fun x : ℚ => 2 * 2^m * x) eq

#print axioms chv_seed
#print axioms chv_anchor
#print axioms chv_identity

end FiveSeedForest
