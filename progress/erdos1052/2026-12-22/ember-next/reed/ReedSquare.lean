import ReedGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A common square identity for the two sides of the width inequality. -/
theorem reed_square {P : ℕ} (eq : x^2+4*B=4*q*H+q^2)
    (link : 2*P*d+x=2*H+q) (sum : 2*Y=x+q) :
    Y^2+B=q*Y+q*H ∧ P*d*(H+Y)=H^2+B := by
  have core : Y^2+B=q*Y+q*H := by
    nlinarith only [eq,congrArg (fun a : ℕ => a^2) sum,congrArg (q*·) sum]
  have step : P*d+Y=H+q := by rw [mul_assoc] at link;omega
  exact ⟨core,by nlinarith only [core,congrArg (· * (H+Y)) step]⟩

theorem reed_coprime {P : ℕ} (choice : P=1 ∨ P=2^u) (dp : d.Prime)
    (big : 2^v+1<d) (vp : 0<v) : Nat.Coprime (2^v+1) (P*d) := by
  have od : Odd (2^v+1) := by
    have dv : 2∣2^v := pow_dvd_pow 2 (show 1≤v by omega)
    exact Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime (2^v+1) P := by
    rcases choice with rfl|rfl
    · simp
    exact (Nat.coprime_two_right.mpr od).pow_right _
  have cd := dp.coprime_iff_not_dvd.mpr (fun dv => big.not_ge (Nat.le_of_dvd (Nat.succ_pos _) dv))
  exact cp.mul_right cd.symm

theorem reed_div {P : ℕ} (index : e=7*v) (eq : P*d*(H+Y)=H^2+B)
    (sq : H^2=B*2^e) (cop : Nat.Coprime (2^v+1) (P*d)) : 2^v+1∣H+Y := by
  have seed : 2^v+1∣2^e+1 := by
    rw [index,mul_comm,pow_mul]
    simpa only [one_pow] using (show Odd (7:ℕ) by decide).nat_add_dvd_pow_add_pow (2^v) 1
  apply cop.dvd_of_dvd_mul_left
  rw [eq,sq,←mul_add_one]
  exact dvd_mul_of_dvd_right seed _

#print axioms reed_square
#print axioms reed_coprime
#print axioms reed_div

end FiveSeedForest
