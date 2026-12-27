import AntirrhinumWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p : ℕ}

theorem atr_balance (big : 8192≤p) : ((p:ℚ)-atyA p)*atyRate p=atyA p := by
  have high : 8192≤(p:ℚ) := by exact_mod_cast big
  have bound : atyA p≤2 := by unfold atyA;split <;> norm_num
  have den : 0<(p:ℚ)-atyA p := by linarith only [high,bound]
  exact mul_div_cancel₀ _ den.ne'

theorem atr_mean (big : 8192≤p) : (∑ z∈alnBox p,atrW p z)=0 := by
  have h := atr_formula big (fun t => t)
  rw [h,atr_balance big]
  ring

theorem atr_square (big : 8192≤p) :
    (∑ z∈alnBox p,(atrW p z)^2)=(p:ℚ)^2*atyRate p := by
  have h := atr_formula big (fun t => t^2)
  rw [h]
  have one := atr_balance big
  calc
    _ = (p:ℚ)*(atyA p*atyRate p+atyA p) := by rw [pow_two,←mul_assoc,one];ring
    _ = _ := by
      have inner : atyA p*atyRate p+atyA p=(p:ℚ)*atyRate p := by linarith only [one]
      rw [inner]
      ring

def atrTerm (A : Finset ℕ) (z : ℕ×ℕ) : ℚ := ∏ p∈A,atrW p z

def atrFactor (A B : Finset ℕ) (p : ℕ) (z : ℕ×ℕ) : ℚ :=
  if p∈A∩B then (atrW p z)^2 else atrW p z

theorem atr_period (A B : Finset ℕ) (p : ℕ) : AlnPeriodic p (atrFactor A B p) := by
  intro x y h _
  change x.1%p=y.1%p at h
  unfold atrFactor atrW
  rw [h]

-- Factor the two products following AlnusProduct.aln_cross.
theorem atr_cross (A B : Finset ℕ) (z : ℕ×ℕ) :
    atrTerm A z*atrTerm B z=∏ p∈A∪B,atrFactor A B p z := by
  have sub : ((A∪B).filter fun p => p∈A∩B)=A∩B := by
    ext p
    simp only [mem_filter,mem_union,mem_inter]
    tauto
  unfold atrTerm
  rw [←prod_union_inter]
  conv_lhs =>
    rhs
    rw [←sub,prod_filter]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold atrFactor
  split <;> simp [pow_two]

#print axioms atr_balance
#print axioms atr_mean
#print axioms atr_square
#print axioms atr_period
#print axioms atr_cross

end FiveSeedForest
