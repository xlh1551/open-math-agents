import DillTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_trial (main : A*d^2+C ≡ d*q [MOD 2^j])
    (odd : Odd d) (cap : q<2^w) (ne : q≠A+C)
    (ok : dillTrial A C (2^w) k a b=true)
    (wide : 2^w∣b) (room : b*2^(4*k)∣2^j)
    (legal : Ivy z) (eq : d=a+b*z) : False := by
  have mod : d ≡ a [MOD 2^w] := by
    rw [eq,add_comm]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left wide z)
  have step := dill_mod main mod (dvd_trans wide (dvd_trans (dvd_mul_right _ _) room))
  simp only [dillTrial,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  have check : A*a^2+C ≡ a*dillGuess A C (2^w) a [MOD 2^w] := ok.1
  have r := ((mod.mul_right _).trans (check.symm.trans step)).trans (mod.symm.mul_right q)
  have aux := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr odd).pow_right w).symm r
  have hit : dillGuess A C (2^w) a=q := aux.eq_of_lt_of_lt (Nat.mod_lt _ (by positivity)) cap
  rw [hit] at ok
  exact dill_tail main (ok.2.resolve_left ne) room legal eq

#print axioms dill_trial

end FiveSeedForest
