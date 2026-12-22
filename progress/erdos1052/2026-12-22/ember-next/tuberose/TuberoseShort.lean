import TuberoseGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_short (mb : m≤b) (bl : b≤L)
    (small : s≤4*L+2*(S m).card+2) (charge : ∀ n, 33^n*(S n).card≤2^23*40^n) :
    33^b*s≤((13500000+18*(L-b))*2^23)*40^b := by
  have up : 33^b*(S m).card≤2^23*40^b := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mb
    rw [pow_add,pow_add,mul_right_comm _ (33^k),←mul_assoc]
    exact Nat.mul_le_mul (charge m) (Nat.pow_le_pow_left (by decide) k)
  have le : s≤4*b+2*(S m).card+2+4*(L-b) := by omega
  have base : 33^b≤40^b := Nat.pow_le_pow_left (by decide) _
  have extra := Nat.mul_le_mul_left (L-b) base
  have := quinoa_charge b
  apply (Nat.mul_le_mul_left (33^b) le).trans
  rw [mul_add,mul_add (33^b),mul_add (33^b),mul_left_comm (33^b) 4,
    mul_left_comm (33^b) 2,mul_left_comm (33^b) 4,mul_comm (33^b) (L-b)]
  rw [add_mul 13500000,add_mul,mul_right_comm 18 (L-b),mul_assoc (18*2^23)]
  omega

theorem tuberose_strict (od : Odd x) (pos : 0<b) (small : x≤2^b) : x<2^b := by
  apply lt_of_le_of_ne small
  intro eq
  have dv : 2∣x := by rw [eq];exact dvd_pow_self _ pos.ne'
  exact Nat.not_even_iff_odd.mpr od (even_iff_two_dvd.mpr dv)

#print axioms tuberose_short
#print axioms tuberose_strict

end FiveSeedForest
