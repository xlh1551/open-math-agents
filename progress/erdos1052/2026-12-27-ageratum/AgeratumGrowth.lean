import AgeratumPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P T X a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem agr_quadratic (ht : 4≤t) : t*t≤2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith

theorem agr_parameters (C B L : ℕ) :
    ∃ D t x : ℕ, D=2^(16*C*C.factorial) ∧ C≤D ∧ D≤x ∧ 16≤t ∧ x=2^(2*t) ∧
      2*t*D.factorial*C*2^t≤x ∧ B+L+16≤x := by
  let D := 2^(16*C*C.factorial)
  let t := 16 + B + L + D + 2*D.factorial*C
  have cd : C≤D := by
    have le := Nat.mul_le_mul_left (16*C) (show 1≤C.factorial from Nat.factorial_pos _)
    rw [mul_one] at le
    exact le_trans (by omega : C≤16*C*C.factorial) Nat.lt_two_pow_self.le
  have ht : 16≤t := by unfold t; omega
  have tiny : 2*D.factorial*C≤t := by unfold t; omega
  have big : B+L+16+D≤t := by unfold t; omega
  have tx : 2*t<2^(2*t) := Nat.lt_two_pow_self
  refine ⟨D,t,2^(2*t),rfl,cd,by omega,ht,rfl,?_,by omega⟩
  calc
    _ = (2*D.factorial*C*t)*2^t := by ring
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right t tiny).trans (agr_quadratic (by omega)))
    _ = _ := by rw [←pow_add,two_mul]

theorem agr_top_size (xc : C≤x) (large : 16≤x) (cap : A≤x^2+2^(6*x)) :
    4*(A+C*x)<2^(7*x+1) := by
  have square : x^2≤2^(6*x) := by
    have h := Nat.pow_le_pow_left x.lt_two_pow_self.le 2
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have prod : C*x≤x^2 := by rw [pow_two];exact Nat.mul_le_mul_right x xc
  have pos : 0<2^(6*x) := by positivity
  calc
    _ < 2^(6*x)*2^4 := by omega
    _ = 2^(6*x+4) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem agr_budget (K L x : ℕ) (lx : L≤x) :
    L+7*K*x≤4*(2*K+1)*x := by
  rw [show 4*(2*K+1)*x = 7*K*x + K*x + 4*x by ring]
  omega

#print axioms agr_quadratic
#print axioms agr_parameters
#print axioms agr_top_size
#print axioms agr_budget

end FiveSeedForest
