import MarigoldWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_power (sc : u=t+2*w) (eq : v+v=u+3)
    (rp : 16≤R) (tiny : 2^t≤4*R) : 2^v≤R*2^w := by
  by_cases low : v≤w+4
  · have h := Nat.pow_le_pow_right (by decide : 0<2) low
    rw [pow_add,mul_comm] at h
    exact h.trans (Nat.mul_le_mul_right _ rp)
  have step : v+2≤t+w := by omega
  have aux := Nat.pow_le_pow_right (by decide : 0<2) step
  rw [pow_add,pow_add] at aux
  nlinarith only [aux,Nat.mul_le_mul_right (2^w) tiny]

theorem marigold_alpha (xv : X.natAbs=2^v) (wv : w≤v)
    (high : 2^v≤R*2^w) (pr : P.natAbs≤R) :
    ∃ α : ℤ, α*2^w=-(P*X) ∧ α.natAbs≤R^2 := by
  have dv : (2:ℤ)^w∣X := by
    rw [Int.natAbs_dvd_natAbs.symm,Int.natAbs_pow,xv]
    exact pow_dvd_pow 2 wv
  obtain ⟨α,id⟩ := dvd_neg.mpr (dvd_mul_of_dvd_right dv P)
  refine ⟨α,by rw [mul_comm];exact id.symm,?_⟩
  have eq := congrArg Int.natAbs id
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,xv] at eq
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^w)
  change P.natAbs*2^v=2^w*α.natAbs at eq
  rw [←eq,pow_two]
  exact (Nat.mul_le_mul pr high).trans_eq (by ring)

theorem marigold_gamma (pr : P.natAbs≤R) (rp : 16≤R) (tiny : 2^t≤4*R) :
    (P^2*2^t).natAbs≤R^4 := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  change P.natAbs^2*2^t≤R^4
  have le : 2^t≤R^2 := by nlinarith
  rw [show R^4=R^2*R^2 by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left pr 2) le

#print axioms marigold_power
#print axioms marigold_alpha
#print axioms marigold_gamma

end FiveSeedForest
