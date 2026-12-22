import NasturtiumDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_common (h₀ : 1+A*1 ≡ X [MOD 15])
    (h₁ : 1+A*a ≡ X [MOD 15]) (h₂ : 1+A*(a^2+2^t*A^2) ≡ X [MOD 15]) :
    15∣A ∧ X%15=1 := by
  rw [mul_one] at h₀
  have one := Nat.ModEq.add_left_cancel' 1 (h₀.trans h₁.symm)
  have two := one.trans (one.mul_right a)
  rw [mul_assoc,←sq] at two
  have three := Nat.ModEq.add_left_cancel' 1 (h₀.trans h₂.symm)
  rw [mul_add] at three
  have z : 0 ≡ A*(2^t*A^2) [MOD 15] := by
    apply Nat.ModEq.add_left_cancel' (A*a^2)
    rw [add_zero]
    exact two.symm.trans three
  rw [mul_left_comm,←pow_succ'] at z
  have zero := ((by decide : Nat.Coprime 15 2).pow_right t).dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp z.symm)
  have eq := Nat.mod_eq_zero_of_dvd zero
  rw [Nat.pow_mod] at eq
  have bound := Nat.mod_lt A (by decide : 0<15)
  have clean : A%15=0 := by interval_cases A%15 <;> (first | rfl | norm_num at eq)
  unfold Nat.ModEq at h₀
  exact ⟨Nat.dvd_of_mod_eq_zero clean,by omega⟩

theorem nast_cycle (hit : 2^n%15=1) : n%4=0 := by
  rw [nerine_cycle] at hit
  have := Nat.mod_lt n (by decide : 0<4)
  interval_cases n%4 <;> (first | rfl | norm_num at hit)

#print axioms nast_common
#print axioms nast_cycle

end FiveSeedForest
