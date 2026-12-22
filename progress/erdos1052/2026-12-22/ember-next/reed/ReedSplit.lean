import ReedSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_split (dv : T+1∣R*T^3+Y) (le : R≤Y) :
    ∃ a : ℕ, Y=R+(T+1)*a := by
  have cube : T+1∣T^3+1 := by
    simpa only [one_pow] using (show Odd (3:ℕ) by decide).nat_add_dvd_pow_add_pow T 1
  have first : T+1∣R*T^3+R := by
    rw [←mul_add_one]
    exact dvd_mul_of_dvd_right cube _
  apply (Nat.modEq_iff_exists_eq_add le).mp
  exact Nat.ModEq.add_left_cancel' (R*T^3)
    ((Nat.modEq_zero_iff_dvd.mpr first).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm)

theorem reed_divide (link : Y=R+(T+1)*a) (sq : R^2=B*T)
    (eq : Y^2+B=q*Y+q*(R*T^3)) :
    (T+1)*a^2+2*R*a+B+q*R*T=q*a+q*R*(T^2+1) := by
  rw [link] at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0<T+1 by omega)
  nlinarith only [eq,sq]

theorem reed_reduce (tp : 0<T)
    (eq : (T+1)*a^2+2*R*a+B+q*R*T=q*a+q*R*(T^2+1)) :
    2*R*a+B ≡ q*a+3*q*R [MOD T+1] := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' tp
  have h : (t+1+1)*(a^2+q*R)+(2*R*a+B) =
      (t+1+1)*(q*R*t)+(q*a+3*q*R) := by
    nlinarith only [eq]
  have step : (t+1+1)*(a^2+q*R)+(2*R*a+B) ≡
      (t+1+1)*(q*R*t)+(q*a+3*q*R) [MOD t+1+1] := by rw [h]
  rwa [Nat.modulus_mul_add_modEq_iff,Nat.modEq_modulus_mul_add_iff] at step

#print axioms reed_split
#print axioms reed_divide
#print axioms reed_reduce

end FiveSeedForest
