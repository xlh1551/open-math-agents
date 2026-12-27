import AubrietaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem aub_power (m : T∈ascCandidates S p) :
    2*10^oddCost S T*2^charge T 2≤2^p ∧ 2^p<3*aubOdd S T*2^charge T 2 := by
  let C := oddCost S T
  let j := charge T 2
  let M := aubOdd S T
  have exactPay : arnRatio T*(3*(M:ℚ))*2^j=(2:ℚ)^p+1 := ast_exact m (aub_split_pay m)
  have lo : (11:ℚ)^C≤M := by exact_mod_cast (aub_range m).1
  have price : (2:ℚ)*10^C≤arnRatio T*(3*M) := calc
    _ = 2*((10/11:ℚ)^C*11^C) := by rw [←mul_pow];norm_num
    _ = (2/3*(10/11:ℚ)^C)*(3*11^C) := by ring
    _ ≤ _ := mul_le_mul (aub_product m) (by linarith only [lo]) (by positivity) (ast_nonneg T)
  have lower : 2*10^C*2^j≤2^p+1 := by
    have h := mul_le_mul_of_nonneg_right price (show (0:ℚ)≤2^j by positivity)
    rw [exactPay] at h
    exact_mod_cast h
  have upper : (2:ℚ)^p<3*M*2^j := calc
    _ < arnRatio T*(3*M)*2^j := by rw [exactPay];linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (arn_upper T)) (by positivity)
  refine ⟨?_,by exact_mod_cast upper⟩
  change 2*10^C*2^j≤2^p
  have hp := ast_index m
  have even : 2^p=2*2^(p-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
  rw [mul_assoc,even] at lower ⊢
  omega

theorem aub_ceiling (lo : 2≤C) : 3*79^C<2^(7*C+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [pow_add,←mul_assoc,show 7*(2+k)+1=15+7*k by omega,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) _)
    (by positivity)

theorem aub_exponents (m : T∈ascCandidates S p) :
    let j := charge T 2
    let C := oddCost S T
    j+(3*C+1)≤p ∧ p≤j+7*C := by
  intro j C
  obtain ⟨lower,upper⟩ := aub_power m
  constructor
  · apply le_of_not_gt
    intro bad
    have hi : 2^p<2^(j+(3*C+1)) := Nat.pow_lt_pow_right (by decide) bad
    apply hi.not_ge
    rw [pow_add,pow_succ',pow_mul,mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (by decide) _))) lower
  by_contra! bad
  have step := (Nat.mul_le_mul_left 3 (aub_range m).2).trans_lt (aub_ceiling (ast_result m))
  have h := upper.trans (mul_lt_mul_of_pos_right step (show 0<2^j by positivity))
  rw [←pow_add] at h
  exact h.not_ge (Nat.pow_le_pow_right (by decide) (by unfold C j at *;omega))

#print axioms aub_power
#print axioms aub_ceiling
#print axioms aub_exponents

end FiveSeedForest
