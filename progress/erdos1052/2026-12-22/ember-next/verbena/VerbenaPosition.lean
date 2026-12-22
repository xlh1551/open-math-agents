import VerbenaDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def verbenaZeros : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, z => if z%2=0 then verbenaZeros k (z/2)+1 else 0

def verbenaV (k z : ℕ) := 2*(verbenaZeros k z / 2)+1

theorem verbena_zeros (eq : z=2^l*y) (oy : Odd y) (lt : l<k) :
    verbenaZeros k z=l := by
  induction l generalizing z k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_zero,one_mul] at eq
      rw [verbenaZeros,eq,if_neg (by have := Nat.odd_iff.mp oy;omega)]
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ',mul_assoc] at eq
      rw [verbenaZeros,if_pos (by omega),ih (by omega) (by omega)]

theorem verbena_position (bits : d-1=z+2^n*X) (eq : d-1=2^l*y) (oy : Odd y)
    (lt : l<k) (le : k≤n) (time : 2*n=u+v) (odd : Odd u) (range : l≤v ∧ v≤l+1) :
    verbenaV k z=v := by
  have dv : 2^l∣z := by
    have all : 2^l∣z+2^n*X := by rw [←bits,eq];exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : l≤n)) X)).mpr all
  obtain ⟨a,ha⟩ := dv
  obtain ⟨b,hb⟩ := pow_dvd_pow 2 (show l+1≤n by omega)
  rw [pow_succ] at hb
  have same : 2^l*y=2^l*(a+2*b*X) := by
    rw [mul_add,show 2^l*(2*b*X)=2^l*2*b*X by ring,←hb]
    omega
  have e1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^l) same
  rw [mul_assoc 2] at e1
  have oa : Odd a := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp oy;omega)
  unfold verbenaV
  rw [verbena_zeros ha oa lt]
  have := Nat.odd_iff.mp odd
  omega

#print axioms verbena_zeros
#print axioms verbena_position

end FiveSeedForest
