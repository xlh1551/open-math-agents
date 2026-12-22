import OreganoCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_powers (base : OreganoBox U R N k W 1 1)
    (step : ∀ {x : ℤ} {h : ℕ}, OreganoBox U R N k W x h → OreganoBox U R N k W (α*x) (L*h))
    (j : ℕ) : OreganoBox U R N k W (α^j) (L^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact base
  | succ j ih => rw [pow_succ',pow_succ'];exact step ih

theorem oregano_recur (base : OreganoBox U R N k W 1 1)
    (step : ∀ {x : ℤ} {h : ℕ}, OreganoBox U R N k W x h → OreganoBox U R N k W (α*x) (I^2*h))
    (one : (U:ℤ)∣α) (two : (U:ℤ)∣δ) (eq : α=δ^2+γ*δ)
    (factor : γ.natAbs≤H) (slack : H=2*I)
    (r i j : ℕ) (prec : 2*k≤r+i+2*j) :
    OreganoBox U R N k W (γ^r*α^j*δ^i) (H^r*I^(i+2*j)) := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero,one_mul]
    exact oregano_zero (sedge_divisible one two (by omega))
  | succ r ih =>
    cases i with
    | zero =>
      rw [pow_zero,mul_one]
      apply oregano_mono (oregano_scale _ (oregano_powers base step _))
      rw [Int.natAbs_pow,zero_add,pow_mul I]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor _)
    | succ i =>
      have a := ih i (j+1) (by omega)
      have b := ih (i+2) j (by omega)
      have identity : γ^(r+1)*α^j*δ^(i+1)=
          γ^r*α^(j+1)*δ^i - γ^r*α^j*δ^(i+2) := by
        rw [pow_succ α,eq]; ring
      rw [identity]
      apply oregano_mono (oregano_sub a b)
      rw [show i+2*(j+1)=i+2+2*j by omega,show i+2+2*j=i+1+2*j+1 by omega,
        pow_succ I (i+1+2*j),pow_succ H r]
      exact le_of_eq (by rw [slack];ring)

#print axioms oregano_powers
#print axioms oregano_recur

end FiveSeedForest
