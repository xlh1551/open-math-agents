import JasmineFive
import Mathlib.NumberTheory.Primorial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_factor (phase : b%4=3) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∣b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases prime : b.Prime
    · exact ⟨b,prime,phase,dvd_refl b⟩
    obtain ⟨r,rv,lo,hi⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤b) prime
    obtain ⟨t,eq⟩ := rv
    have lt : t<b := by
      have cmp := Nat.mul_le_mul_right t (show 2≤r by omega)
      omega
    have either : r%4=3 ∨ t%4=3 := by
      rw [eq,Nat.mul_mod] at phase
      have lr := Nat.mod_lt r (by decide : 0<4)
      have lt := Nat.mod_lt t (by decide : 0<4)
      have test : ∀ i j : Fin 4, i.val*j.val%4=3 → i.val=3 ∨ j.val=3 := by decide +kernel
      exact test ⟨_,lr⟩ ⟨_,lt⟩ phase
    rcases either with left|right
    · obtain ⟨p,pp,z,dv⟩ := ih r hi left
      exact ⟨p,pp,z,eq.symm ▸ dvd_mul_of_dvd_left dv t⟩
    obtain ⟨p,pp,z,dv⟩ := ih t lt right
    exact ⟨p,pp,z,eq.symm ▸ dvd_mul_of_dvd_right dv r⟩

#print axioms kerria_factor

end FiveSeedForest
