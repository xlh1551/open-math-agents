import IndigoCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_word {W : ℕ} (ok : indigoRun w W C n a b=true) (room : 2^w∣b*2^n)
    (legal : Ivy z) (eq : d=a+b*z) :
    ∃ r : ℕ, d ≡ r [MOD 2^w] ∧ indigoTrial w W C r=true := by
  induction n using Nat.strong_induction_on generalizing a b z with
  | h n ih =>
    cases n with
    | zero =>
      rw [indigoRun] at ok
      rw [pow_zero,mul_one] at room
      refine ⟨a,?_,ok⟩
      rw [eq,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left room z)
    | succ n =>
      rw [indigoRun,Bool.and_eq_true] at ok
      rcases yucca_split legal with ⟨t,rfl,hit⟩|⟨t,rfl,hit⟩
      · refine ih n (by omega) ok.1 ?_ hit ?_
        · rwa [show 2*b*2^n=b*2^(n+1) by rw [pow_succ'];ring]
        rw [eq];ring
      refine ih (n-3) (by omega) ok.2 ?_ hit ?_
      · apply dvd_trans room
        rw [show 16*b*2^(n-3)=b*2^(4+(n-3)) by rw [pow_add];ring]
        exact mul_dvd_mul_left b (pow_dvd_pow 2 (by omega))
      rw [eq];ring

#print axioms indigo_word

end FiveSeedForest
