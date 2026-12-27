import ArnicaWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n F j A k : ℕ} {S T : Finset ℕ}

theorem arn_ratio (D : Data n S) (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n)
    (zero : ∀ s∈S,charge (forest (ordinary n S) F) s=0) :
    let W := forest (ordinary n S) F
    arnRatio W=(F:ℚ)/2^(charge W 2) := by
  intro W
  have no2 : 2∉S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have balance : F*shiftProduct W=(∏s∈insert 2 S,s^charge W s)*∏q∈W,q :=
    arn_balance D pos clean cap
  rw [prod_insert no2,prod_eq_one (s:=S) (fun s m => by rw [zero s m,pow_zero]),mul_one] at balance
  have cast : (F:ℚ)*(∏ q∈W,((q:ℚ)+1)) = 2^(charge W 2)*∏ q∈W,(q:ℚ) := by
    change F*(∏ q∈W,(q+1)) = 2^(charge W 2)*∏ q∈W,q at balance
    have lifted := congrArg (fun x : ℕ => (x:ℚ)) balance
    push_cast at lifted
    exact lifted
  unfold arnRatio
  rw [prod_div_distrib]
  apply (div_eq_div_iff (show (∏ q∈W,((q:ℚ)+1))≠0 from
    (prod_pos (fun _ _ => by positivity)).ne') (by positivity)).mpr
  rw [mul_comm]
  exact cast.symm

-- The dyadic argument in FiveBinaryDyadicLeaves needs only a ratio
-- between 1/2 and 1, now supplied directly by the terminal weights.
theorem arn_dyadic (pos : 0<F) (src : (A+1)*F=A*2^k+1) (ha : 1<A) (hk : 0<k)
    (low : (1/2:ℚ)<(F:ℚ)/2^j) (high : (F:ℚ)/2^j≤1) : j=k := by
  have lower : F≤2^j := by
    exact_mod_cast (div_le_one (by positivity)).mp high
  have upper : 2^j<2*F := by
    have h := (lt_div_iff₀ (by positivity)).mp low
    exact_mod_cast (show (2:ℚ)^j<2*(F:ℚ) by linarith)
  have big : 1<(2:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have lt : F<2^k := by
    by_contra! no
    have bound := Nat.mul_le_mul_left (A+1) no
    nlinarith [bound]
  have twice : 2^k<2*F := by
    by_contra! no
    have bound := Nat.mul_le_mul_left A no
    nlinarith [bound,Nat.mul_le_mul_right F (show 2≤A by omega)]
  by_contra ne
  rcases lt_or_gt_of_ne ne with left|right
  · have h := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤k by omega)
    rw [pow_succ] at h
    omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at h
  omega

theorem arn_floor (src : (A+1)*F=A*2^k+1) (ratio : arnRatio T=(F:ℚ)/2^k) :
    ∀ r∈T,A<r := by
  have cast : ((A:ℚ)+1)*F=A*(2:ℚ)^k+1 := by exact_mod_cast src
  have lt : (A:ℚ)/(A+1)<arnRatio T := by
    rw [ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  intro r rm
  have cut := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt.trans_le (arn_single rm))
  exact_mod_cast (show (A:ℚ)<r by linarith)

-- The final arithmetic of FiveBinaryEveryQuotient.gap_contradiction.
theorem arn_impossible {X K H : ℚ} (largeA : 8≤X) (largeK : 8≤K)
    (identity : (X+1)*H=X*K+1) (dens : 21*X*(1-H/K)≤16) : False := by
  have kpos : 0<K := by linarith
  have mult := mul_le_mul_of_nonneg_right dens kpos.le
  have clean : 21*X*(K-H)≤16*K := by
    calc _ = (21*X*(1-H/K))*K := by field_simp [kpos.ne']
         _ ≤ _ := mult
  have outer := mul_le_mul_of_nonneg_right clean (show 0≤X+1 by linarith)
  have eq := congrArg (fun x : ℚ => 21*X*x) identity
  have ak := mul_le_mul_of_nonneg_left largeK (show 0≤X by linarith)
  have ka := mul_le_mul_of_nonneg_right largeA kpos.le
  nlinarith only [outer,eq,ak,ka,largeA]

#print axioms arn_ratio
#print axioms arn_dyadic
#print axioms arn_floor
#print axioms arn_impossible

end FiveSeedForest
