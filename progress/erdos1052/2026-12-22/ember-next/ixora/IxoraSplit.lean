import IxoraWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixora_split (np : 0<n) (zp : 0<z) (zn : z<n)
    (hit : (1+n*Y)*(1+n*z) ≡ 1+n*n*D [MOD n*(n*n)]) :
    Y^2+D ≡ Y/n+1 [MOD n] := by
  have step : Y+z+n*(Y*z) ≡ n*D [MOD n*n] := by
    apply Nat.ModEq.mul_left_cancel' np.ne'
    apply Nat.ModEq.add_left_cancel' 1
    convert hit using 1 <;> ring
  have low : Y+z ≡ 0 [MOD n] := by
    have left : n*(Y*z) ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have right : n*D ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact (by simpa only [add_zero] using left.symm.add_left (Y+z) : Y+z ≡ Y+z+n*(Y*z) [MOD n]).trans
      ((step.of_dvd (dvd_mul_right _ _)).trans right)
  obtain ⟨H,eq⟩ := Nat.modEq_zero_iff_dvd.mp low
  have high : H+Y*z ≡ D [MOD n] := by
    rw [eq,←mul_add] at step
    exact Nat.ModEq.mul_left_cancel' np.ne' step
  have hp : H≠0 := by intro no;rw [no,mul_zero] at eq;omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [Nat.mul_succ] at eq
  have div : Y/n=t := by
    rw [show Y=n-z+n*t by omega,Nat.add_mul_div_left _ _ np,Nat.div_eq_of_lt (by omega),zero_add]
  rw [div]
  apply Nat.ModEq.add_right_cancel' (Y*z)
  have zero := low.mul_left Y
  rw [mul_add,mul_zero,←sq] at zero
  rw [add_right_comm]
  apply (zero.add_right D).trans
  rw [zero_add]
  exact high.symm

#print axioms ixora_split

end FiveSeedForest
