import RuelliaRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_pow (i : ℕ) :
    (i%4=0 ∧ 2^i%15=1) ∨ (i%4=1 ∧ 2^i%15=2) ∨
    (i%4=2 ∧ 2^i%15=4) ∨ (i%4=3 ∧ 2^i%15=8) := by
  rw [nerine_cycle]
  rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with h|h|h|h <;> rw [h] <;> decide

theorem rll_ratio (r5 : 5≤r) (ri : r ≤ i) (rp : r%4=1)
    (np : N=2^i) (ap : A=2^(i-r)) :
    0<A ∧ 32*A≤N ∧ N%15=2*A%15 ∧
    ((2*A^2≤N) ∨ (2*r ≤ i ∧ A^2=N*2^(i-2*r))) := by
  have bit := rll_pow r
  have eq : N=2^r*A := by rw [np,ap,←pow_add,Nat.add_sub_of_le ri]
  have md := (show 2^r ≡ 2 [MOD 15] by unfold Nat.ModEq;omega).mul_right A
  rw [←eq] at md
  refine ⟨by rw [ap];positivity,?_,md,?_⟩
  · rw [eq]
    exact Nat.mul_le_mul_right A (Nat.pow_le_pow_right (by decide : 0<2) r5)
  rw [ap,np,←pow_mul]
  by_cases h : 2*r ≤ i
  · right
    rw [←pow_add,show (i-r)*2=i+(i-2*r) by omega]
    exact ⟨h,rfl⟩
  left
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rll_weak (lo : (2*C+b)^2<4*N*(s+2)) : C^2<N*(s+2) := by
  have le := Nat.pow_le_pow_left (show 2*C≤2*C+b by omega) 2
  nlinarith only [le,lo]

theorem rll_parent (form : C+A+1=N) (size : D+2*A=N)
    (lo : C^2<N*(s+2)) : D≤s+3 := by
  have ex : C^2+2*N=N*D+(A+1)^2 := by
    nlinarith only [congrArg (· ^ 2) form,congrArg (· * N) size,congrArg (· * (A+1)) form]
  have step : N*D<N*(s+4) := by
    rw [mul_add] at lo ⊢
    omega
  have := Nat.lt_of_mul_lt_mul_left step
  omega

#print axioms rll_pow
#print axioms rll_ratio
#print axioms rll_weak
#print axioms rll_parent

end FiveSeedForest
