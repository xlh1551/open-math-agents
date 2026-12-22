import FernPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_pair_cases (oe : e%2=1) (oh : h%2=1)
    (split : e+u=2*j) (width : 2*h+2≤j) (high : 3≤h) (bad : e+3≤4*h)
    (short : min u h≤j-2*h+4) (bd : u^2<(2*e-u)*(e+6-4*h)) :
    (h=5 ∧ e=17 ∧ j=12) ∨ (h=7 ∧ e=25 ∧ j=17) := by
  have side : 4*h≤e+5 := by
    by_contra! no
    rw [show e+6-4*h=0 by omega,mul_zero] at bd
    omega
  have region : u<2*e := by
    by_contra! no
    rw [show 2*e-u=0 by omega,zero_mul] at bd
    omega
  have tight : u^2< (2*e-u)*3 := bd.trans_le (Nat.mul_le_mul_left _ (by omega))
  have small : e≤2*u+7 := by omega
  have top : u≤12 := by
    have cmp : u^2<9*u+42 := by omega
    by_contra! no
    nlinarith only [cmp,no]
  have bottom : 7≤u := by omega
  interval_cases u <;> omega

theorem fern_pair_test (H : NettleUpper e d f a j h q)
    (cap : 3*(2^j-d)*2^h<8*2^j)
    (cases : (h=5 ∧ e=17 ∧ j=12) ∨ (h=7 ∧ e=25 ∧ j=17)) : False := by
  have product := H.df
  have below := H.below
  have dv : f∣2^e+1 := ⟨d,by rw [mul_comm];exact product.symm⟩
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have low : 32<f := by
      by_contra! no
      have := Nat.mul_le_mul (show d≤4095 by omega) no
      omega
    have high : f<35 := by
      by_contra! no
      have := Nat.mul_le_mul (show 3755≤d by omega) no
      omega
    interval_cases f <;> revert dv <;> decide
  have low : 256<f := by
    by_contra! no
    have := Nat.mul_le_mul (show d≤131071 by omega) no
    omega
  have high : f<262 := by
    by_contra! no
    have := Nat.mul_le_mul (show 128342≤d by omega) no
    omega
  interval_cases f <;> revert dv <;> decide

#print axioms fern_pair_cases
#print axioms fern_pair_test

end FiveSeedForest
