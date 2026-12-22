import GorseError

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gorse_even (ek : e*k%8=2) : 2∣k ∨ 2∣e := by
  exact Nat.prime_two.dvd_mul.mp (show 2∣e*k by omega) |>.symm

theorem gorse_exact (large : 3≤A) (kp : k<5*A) (ev : 2∣k)
    (left : 2*(A*2^u)<2*(k*2^a)+2^u) (right : 2*(k*2^a)<2*(A*2^u)+2^u) :
    A*2^u=k*2^a := by
  have close : u≤a+2 := by
    by_contra! high
    have far := Nat.pow_le_pow_right (by decide : 0<2) (show a+3≤u by omega)
    rw [pow_add] at far
    have step := Nat.mul_le_mul_left k far
    have upper := Nat.mul_le_mul_right (2^u) kp.le
    have mult := Nat.mul_le_mul_right (2^u) large
    nlinarith only [left,step,upper,mult,Nat.zero_le (2^u)]
  have dv : 2^u∣2*(k*2^a) := by
    apply dvd_trans (pow_dvd_pow 2 close)
    obtain ⟨y,rfl⟩ := ev
    exact ⟨y,by rw [pow_add];ring⟩
  have da : 2^u∣2*(A*2^u) := dvd_mul_of_dvd_right (dvd_mul_left _ A) _
  have md := (Nat.modEq_zero_iff_dvd.mpr da).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm
  have := md.le_of_lt_add left
  have := md.symm.le_of_lt_add right
  omega

theorem gorse_twice (odd : A%2=1) (ek : e*k%8=2) (oe : e%2=1)
    (kp : k<5*A) (eq : A*2^u=k*2^a) : k=2*A := by
  have cp := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right a
  have dv : A∣k*2^a := by rw [←eq];exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := cp.dvd_of_dvd_mul_right dv
  have small : z<5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le A)
    rwa [←hz,mul_comm A 5]
  have ev : 2∣k := (gorse_even ek).resolve_right (by omega)
  have nz : k≠0 := by intro ze;rw [ze,mul_zero] at ek;omega
  have ze : 2∣z := (Nat.prime_two.dvd_mul.mp (show 2∣A*z by rwa [←hz])).resolve_left
    (by omega)
  rcases (show z=0 ∨ z=2 ∨ z=4 by omega) with h|h|h
  · rw [h,mul_zero] at hz;omega
  · rw [hz,h,mul_comm]
  rw [hz,h,←mul_assoc] at ek;omega

#print axioms gorse_even
#print axioms gorse_exact
#print axioms gorse_twice

end FiveSeedForest
