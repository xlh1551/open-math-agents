import SedgeStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_radius (H : SedgeBox (T+1) R N k α h) (np : 2≤N)
    (bp : 0<B) (sq : R^2=B*T) : SedgeBox (T+1) R N k ((R:ℤ)*α) (2*B*h) := by
  intro i b hb
  have step : SedgeBox (T+1) R N k ((R:ℤ)^2*α) (2*B*h) := by
    have mid := sedge_power H (by omega) (show 2*1≤N by omega)
    rw [pow_one] at mid
    have fin := sedge_scale (B:ℤ) mid
    rw [Int.natAbs_natCast,←mul_assoc (B:ℤ),←mul_assoc B,mul_comm B 2] at fin
    have sq' : (R:ℤ)^2=(B:ℤ)*T := by exact_mod_cast sq
    rw [sq']
    exact fin
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have le : h≤2*B*h := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨z,eq,sz⟩ := sedge_mono H le i 1 le_rfl
    rw [pow_one,mul_comm α] at eq
    rw [pow_zero,mul_one]
    exact ⟨z,eq,sz⟩
  obtain ⟨z,eq,sz⟩ := step i 0 (by decide)
  rw [pow_zero,mul_one] at eq
  rw [pow_one,show (R:ℤ)*α*R=(R:ℤ)^2*α by ring]
  exact ⟨z,eq,sz⟩

#print axioms sedge_radius

end FiveSeedForest
