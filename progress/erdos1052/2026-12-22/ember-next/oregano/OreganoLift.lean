import OreganoRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_lift (base : OreganoBox U R N k W 1 1)
    (step : ∀ {x : ℤ} {h : ℕ}, OreganoBox U R N k W x h → OreganoBox U R N k W (α*x) (I^2*h))
    (eq : α=β^2-γ^2) (div : (U:ℤ)∣β-γ)
    (factor : (2*γ).natAbs≤H) (small : I+γ.natAbs≤H) (slack : H=2*I) (prec : 2*k≤r+1) :
    OreganoBox U R N k W ((2*γ)^r*β) (H^(r+1)) := by
  have one : (U:ℤ)∣α := by
    rw [eq,sq_sub_sq]
    exact dvd_mul_of_dvd_right div _
  have recu := oregano_recur base step one div
    (show α=(β-γ)^2+2*γ*(β-γ) by rw [eq];ring) factor slack r 1 0 (by omega)
  rw [pow_zero,mul_one,pow_one,mul_zero,add_zero,pow_one] at recu
  have other := oregano_scale ((2*γ)^r*γ) base
  rw [mul_one,Int.natAbs_mul,Int.natAbs_pow,mul_one] at other
  have bound := oregano_add recu other
  rw [←mul_add,sub_add_cancel] at bound
  apply oregano_mono bound
  calc
    _ ≤ H^r*I+H^r*γ.natAbs :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor _)) _
    _ = H^r*(I+γ.natAbs) := by ring
    _ ≤ _ := by rw [pow_succ H r];exact Nat.mul_le_mul_left _ small

#print axioms oregano_lift

end FiveSeedForest
