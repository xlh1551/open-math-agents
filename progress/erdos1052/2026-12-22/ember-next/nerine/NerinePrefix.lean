import NerineMax

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_fifteen (legal : Ivy z) : z%15=0 := by
  induction legal <;> omega

theorem nerine_prefix (legal : Ivy z) (i : ℕ) :
    z/2^i%15=0 ∨ z/2^i%15=1 ∨ z/2^i%15=3 ∨ z/2^i%15=7 := by
  induction legal generalizing i with
  | zero => simp
  | @even z L ih =>
    cases i with
    | zero => have := nerine_fifteen L;rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,show 2*z/2=z by omega]
      exact ih i
  | @ones z L ih =>
    by_cases sm : i<4
    · have := nerine_fifteen L
      interval_cases i <;> norm_num <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt sm)
    rw [pow_add,←Nat.div_div_eq_div_mul,show (16*z+15)/2^4=z by omega]
    exact ih k

theorem nerine_cycle (k : ℕ) : 2^k%15=2^(k%4)%15 := by
  have h := (show 2^4 ≡ 1 [MOD 15] by decide).pow (k/4)
  rw [←pow_mul,one_pow] at h
  have r := h.mul_right (2^(k%4))
  rwa [←pow_add,one_mul,Nat.div_add_mod] at r

theorem nerine_cofactor (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1) : f%15=3 := by
  have := nerine_fifteen legal
  have dp := H.big
  have dm : d%15=1 := by omega
  have r := congrArg (· % 15) H.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,show e%4=1 by omega] at r
  exact r

#print axioms nerine_fifteen
#print axioms nerine_prefix
#print axioms nerine_cycle
#print axioms nerine_cofactor

end FiveSeedForest
