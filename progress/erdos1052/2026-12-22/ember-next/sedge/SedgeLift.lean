import SedgeRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_lift (rp : 0<R) (np : 0<N) (up : 0<U)
    (step : ∀ {x : ℤ} {h : ℕ}, SedgeBox U R N k x h → SedgeBox U R N k (α*x) (L*h))
    (eq : α=β^2-γ^2) (div : (U:ℤ)∣β-γ)
    (factor : (2*γ).natAbs≤H) (small : 1+γ.natAbs≤H) (slack : L+1≤H) (prec : 2*k≤r+1) :
    SedgeBox U R N k ((2*γ)^r*β) (H^(r+1)) := by
  have one : (U:ℤ)∣α := by
    rw [eq,sq_sub_sq]
    exact dvd_mul_of_dvd_right div _
  have recu := sedge_recur rp np up step one div
    (show α=(β-γ)^2+2*γ*(β-γ) by rw [eq];ring) factor slack r 1 0 (by omega)
  rw [pow_zero,mul_one,pow_one,pow_zero,mul_one] at recu
  have other := sedge_scale ((2*γ)^r*γ) (sedge_one (k:=k) rp np up)
  rw [mul_one,Int.natAbs_mul,Int.natAbs_pow,mul_one] at other
  have bound := sedge_add recu other
  rw [←mul_add,sub_add_cancel] at bound
  apply sedge_mono bound
  calc
    _ ≤ H^r+H^r*γ.natAbs :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor _)) _
    _ = H^r*(1+γ.natAbs) := by ring
    _ ≤ _ := by rw [pow_succ H r];exact Nat.mul_le_mul_left _ small

theorem sedge_witness (box : SedgeBox U R N k α h) :
    ∃ z : ℤ, α ≡ z [ZMOD (U:ℤ)^k] ∧
      z.natAbs ≤ h*(N^(k-1)*R*U^(k-1)) := by
  simpa only [pow_zero,mul_one,one_mul] using box 0 0 (by decide)

#print axioms sedge_lift
#print axioms sedge_witness

end FiveSeedForest
