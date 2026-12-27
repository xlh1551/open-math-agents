import AstrantiaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p z j : ℕ} {S T : Finset ℕ}

theorem ast_exact (m : T∈ascCandidates S p) (pay : ascPay S T=2^(charge T 2)*z) :
    arnRatio T*(3*(z:ℚ))*2^(charge T 2)=(2:ℚ)^p+1 := by
  have res := (asc_mem.mp m).2.2.2.2.1
  have eq := arn_identity (Nat.odd_iff.mpr (show p%2=1 by omega))
  have bal := asc_balance m
  rw [pay] at bal
  change arnU p*(∏r∈T,(r+1))=2^(charge T 2)*z*∏r∈T,r at bal
  have lift := congrArg (fun x : ℕ => (x:ℚ)) bal
  have three := congrArg (fun x : ℕ => (x:ℚ)) eq
  push_cast at lift three
  unfold arnRatio
  rw [prod_div_distrib]
  have pos : 0<∏r∈T,((r:ℚ)+1) := prod_pos (fun _ _ => by positivity)
  field_simp
  rw [three]
  linear_combination -3*lift

theorem ast_range {x : ℚ} (eq : x*(3*(z:ℚ))*2^j=(2:ℚ)^p+1)
    (alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53) (lo : 1/2<x) (hi : x≤1) :
    j+4≤p ∧ p≤j+8 := by
  have zl : (11:ℚ)≤z := by exact_mod_cast (show 11≤z by omega)
  have zh : (z:ℚ)≤53 := by exact_mod_cast (show z≤53 by omega)
  have one : (1:ℚ)≤2^j := one_le_pow₀ (by norm_num)
  constructor
  · by_contra! bad
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show p≤j+3 by omega)
    rw [pow_add] at h
    have low : (33:ℚ)/2≤x*(3*z) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right low (show (0:ℚ)≤2^j by positivity)]
  by_contra! bad
  have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show j+9≤p by omega)
  rw [pow_add] at h
  have high : x*(3*z)≤159 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right high (show (0:ℚ)≤2^j by positivity)]

theorem ast_ratio (m : T∈ascCandidates S p) (pay : ascPay S T=2^(charge T 2)*z)
    (p31 : 31≤p) (alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53) (lo : 1/2<arnRatio T) :
    ∃ d : ℕ,4≤d ∧ d≤8 ∧ (2:ℚ)^d/(3*z)<arnRatio T ∧
      arnRatio T≤(1+1/(2:ℚ)^31)*(2:ℚ)^d/(3*z) := by
  have eq := ast_exact m pay
  obtain ⟨low,high⟩ := ast_range eq alt lo (arn_upper T)
  let j := charge T 2
  let d := p-j
  have split : (2:ℚ)^d*2^j=2^p := by rw [←pow_add,show d+j=p by unfold d j;omega]
  have zp : 0<z := by omega
  have pos : (0:ℚ)<3*z := by positivity
  refine ⟨d,by unfold d j;omega,by unfold d j;omega,?_,?_⟩
  · apply (div_lt_iff₀ pos).mpr
    apply lt_of_mul_lt_mul_right _ (show (0:ℚ)≤2^j by positivity)
    rw [split]
    change (2:ℚ)^p < arnRatio T*(3*z)*2^(charge T 2)
    rw [eq]
    linarith
  apply (le_div_iff₀ pos).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<2^j by positivity)
  rw [mul_assoc (1+1/(2:ℚ)^31),split]
  unfold j
  rw [eq]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) p31
  linarith

#print axioms ast_exact
#print axioms ast_range
#print axioms ast_ratio

end FiveSeedForest
