import AgrostemmaNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem ags_parameters (C B L N : ℕ) :
    ∃ D R t x : ℕ, 16≤t ∧ x=2^(2*t) ∧ D=2^(16*C*C.factorial) ∧ C≤D ∧
      R=4*D.factorial ∧ R≤x ∧ 4*C*x+1≤x^2 ∧
      2*t*R.factorial*C*2^t≤x ∧ B+L+N+16≤x := by
  let D := 2^(16*C*C.factorial)
  let R := 4*D.factorial
  let t := 16+B+L+N+R+4*C+2*R.factorial*C
  have cd : C≤D := by
    have le := Nat.mul_le_mul_left (16*C) (show 1≤C.factorial from Nat.factorial_pos _)
    rw [mul_one] at le
    exact le_trans (by omega : C≤16*C*C.factorial) Nat.lt_two_pow_self.le
  have big : 16+B+L+N+R+4*C≤t := by unfold t;omega
  have tiny : 2*R.factorial*C≤t := by unfold t;omega
  let x := 2^(2*t)
  have tx : 2*t<x := Nat.lt_two_pow_self
  refine ⟨D,R,t,x,by omega,rfl,rfl,cd,rfl,by omega,?_,?_,by omega⟩
  · rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  calc
    _ = (2*R.factorial*C*t)*2^t := by ring
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right t tiny).trans (agr_quadratic (by omega)))
    _ = _ := by unfold x;rw [←pow_add,two_mul]

theorem ags_size (large : 16≤x)
    (lo : x^4<Y) (hi : Y≤x^4+2^(10*x)) (small : X<2^(10*x)*(8*Y+1)) :
    x<agsNorm X Y ∧ agsNorm X Y<2^(45*x) := by
  have xp : 0<x := by omega
  have xl : x≤x^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right xp (show 1≤4 by decide))
  have xu : x^4≤2^(10*x) := by
    have h := Nat.pow_le_pow_left x.lt_two_pow_self.le 4
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have vv : 8*Y+1≤2^(10*x+5) := by
    have pos : 0<2^(10*x) := by positivity
    rw [pow_add]
    omega
  have uu : 8*X≤2^(20*x+8) := by
    calc
      _ ≤ 8*(2^(10*x)*2^(10*x+5)) := Nat.mul_le_mul_left _
        (small.le.trans (Nat.mul_le_mul_left _ vv))
      _ = _ := by
        rw [←pow_add,show (8:ℕ)=2^3 by decide,←pow_add]
        congr 1
        omega
  have vv' : 8*Y+1≤2^(20*x+8) :=
    vv.trans (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · unfold agsNorm
    have : Y<(8*Y+1)^2 := by nlinarith
    omega
  calc
    _ ≤ (2^(20*x+8))^2 + (2^(20*x+8))*(2^(20*x+8)) + (2^(20*x+8))^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left uu _) (Nat.mul_le_mul uu vv'))
        (Nat.pow_le_pow_left vv' _)
    _ < (2^(20*x+8))^2*2^2 := by
      rw [←pow_two]
      have : 0<(2^(20*x+8))^2 := by positivity
      omega
    _ = 2^((20*x+8)*2+2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem ags_budget (K L x : ℕ) (lx : L≤x) :
    L+4*x+K*(45*x)≤4*(12*K+3)*x := by
  rw [show 4*(12*K+3)*x=K*(45*x)+3*(K*x)+12*x by ring]
  omega

#print axioms ags_parameters
#print axioms ags_size
#print axioms ags_budget

end FiveSeedForest
