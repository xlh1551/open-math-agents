import YuccaWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_inverse (wlo : 3≤w) (odd : Odd d) (cap : q<2^w)
    (eq : d ≡ a [MOD 2^w]) (inv : d*q ≡ 1 [MOD 2^w])
    (check : a*yuccaQ (2^w) a%2^w=1) : yuccaQ (2^w) a=q := by
  have step : a*yuccaQ (2^w) a ≡ 1 [MOD 2^w] := by
    unfold Nat.ModEq
    rw [check,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : w≠0))]
  have r := (eq.mul_right _).trans (step.trans inv.symm)
  have aux := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr odd).pow_right w).symm r
  exact aux.eq_of_lt_of_lt (Nat.mod_lt _ (by positivity)) cap

theorem yucca_low (main : 2^u*x^2+1 ≡ x*q [MOD 2^u*2^u]) :
    x*q ≡ 1 [MOD 2^u] := by
  exact (main.symm.of_dvd (dvd_mul_right _ _)).trans
    (Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _))

#print axioms yucca_inverse
#print axioms yucca_low

end FiveSeedForest
