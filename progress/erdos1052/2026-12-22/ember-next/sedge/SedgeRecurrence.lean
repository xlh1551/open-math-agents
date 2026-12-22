import SedgeRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_powers (rp : 0<R) (np : 0<N) (up : 0<U)
    (step : ∀ {x : ℤ} {h : ℕ}, SedgeBox U R N k x h → SedgeBox U R N k (α*x) (L*h))
    (j : ℕ) : SedgeBox U R N k (α^j) (L^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact sedge_one rp np up
  | succ j ih => rw [pow_succ',pow_succ'];exact step ih

theorem sedge_divisible (one : (U:ℤ)∣α) (two : (U:ℤ)∣δ) (le : k≤j+i) :
    (U:ℤ)^k∣α^j*δ^i := by
  apply dvd_trans (pow_dvd_pow _ le)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd one _) (pow_dvd_pow_of_dvd two _)

theorem sedge_recur (rp : 0<R) (np : 0<N) (up : 0<U)
    (step : ∀ {x : ℤ} {h : ℕ}, SedgeBox U R N k x h → SedgeBox U R N k (α*x) (L*h))
    (one : (U:ℤ)∣α) (two : (U:ℤ)∣δ) (eq : α=δ^2+γ*δ)
    (factor : γ.natAbs≤H) (slack : L+1≤H)
    (r i j : ℕ) (prec : 2*k≤r+i+2*j) :
    SedgeBox U R N k (γ^r*α^j*δ^i) (H^r*L^j) := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero,one_mul]
    exact sedge_zero (sedge_divisible one two (by omega))
  | succ r ih =>
    cases i with
    | zero =>
      rw [pow_zero,mul_one]
      apply sedge_mono (sedge_scale _ (sedge_powers rp np up step _))
      rw [Int.natAbs_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor _)
    | succ i =>
      have a := ih i (j+1) (by omega)
      have b := ih (i+2) j (by omega)
      have identity : γ^(r+1)*α^j*δ^(i+1)=
          γ^r*α^(j+1)*δ^i - γ^r*α^j*δ^(i+2) := by
        rw [pow_succ α,eq]; ring
      rw [identity]
      apply sedge_mono (sedge_sub a b)
      calc
        _ = H^r*L^j*(L+1) := by ring
        _ ≤ H^r*L^j*H := Nat.mul_le_mul_left _ slack
        _ = _ := by ring

#print axioms sedge_powers
#print axioms sedge_divisible
#print axioms sedge_recur

end FiveSeedForest
