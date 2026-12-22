import LarkspurPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_major (rp : 4≤R) (low : n≤R) :
    wisteriaMajor n≤R^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [wisteriaMajor]
    | 1 => simp only [wisteriaMajor,pow_one];omega
    | n+2 =>
      have step : (∑ i ∈ range (n+1), wisteriaMajor i*wisteriaMajor (n-i))≤(n+1)*R^n := by
        calc
          _ ≤ ∑ _i ∈ range (n+1), R^n := by
            apply sum_le_sum
            intro i hi
            have le := Nat.le_of_lt_succ (mem_range.mp hi)
            have h := Nat.mul_le_mul (ih i (by omega) (by omega)) (ih (n-i) (by omega) (by omega))
            rwa [←pow_add,Nat.add_sub_of_le le] at h
          _ = _ := by simp
      rw [wisteria_major]
      apply (Nat.add_le_add (Nat.add_le_add (ih (n+1) (by omega) (by omega))
        (ih n (by omega) (by omega))) step).trans
      have aux : R+1+(n+1)≤R^2 := by nlinarith
      rw [pow_succ' R n,pow_add R n 2,mul_comm (R^n)]
      nlinarith only [Nat.mul_le_mul_right (R^n) aux]

theorem larkspur_coefficient (rp : 4≤R) (low : n≤R)
    (ha : α.natAbs≤R^2) (hb : β.natAbs≤R^4) (hc : γ.natAbs≤R^4) :
    (ulmusCoeff α β γ n).natAbs≤R^(3*n) := by
  have sq : R^4=(R^2)^2 := by rw [←pow_mul]
  rw [sq] at hb hc
  apply (wisteria_coeff ha hb hc n).trans
  have step := Nat.mul_le_mul_right ((R^2)^n) (larkspur_major rp low)
  rw [←pow_mul]
  rwa [←pow_mul,←pow_add,show n+2*n=3*n by omega] at step

#print axioms larkspur_major
#print axioms larkspur_coefficient

end FiveSeedForest
