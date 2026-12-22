import DillTrial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_word (main : A*d^2+C ≡ d*q [MOD 2^j])
    (odd : Odd d) (cap : q<2^w) (ne : q≠A+C)
    (ok : dillRun A C (2^w) k n a b=true)
    (wide : 2^w∣b*2^n) (room : b*2^(4*(k+n))∣2^j)
    (legal : Ivy z) (eq : d=a+b*z) : False := by
  induction n using Nat.strong_induction_on generalizing a b z with
  | h n ih =>
    cases n with
    | zero =>
      rw [dillRun] at ok
      rw [pow_zero,mul_one] at wide
      exact dill_trial main odd cap ne ok wide room legal eq
    | succ n =>
      rw [dillRun,Bool.and_eq_true] at ok
      rw [← Nat.add_assoc] at room
      rcases yucca_split legal with ⟨t,rfl,hit⟩|⟨t,rfl,hit⟩
      · refine ih n (by omega) ok.1 ?_ (dill_room room).1 hit ?_
        · rwa [show 2*b*2^n=b*2^(n+1) by rw [pow_succ'];ring]
        rw [eq];ring
      refine ih (n-3) (by omega) ok.2 ?_ ?_ hit ?_
      · apply dvd_trans wide
        rw [show 16*b*2^(n-3)=b*2^(4+(n-3)) by rw [pow_add];ring]
        exact mul_dvd_mul_left b (pow_dvd_pow 2 (by omega))
      · exact dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))) (dill_room room).2
      rw [eq];ring

theorem dill_run (main : A*d^2+C ≡ d*q [MOD 2^j])
    (eight : d%8=1) (ivy : Ivy (d-1)) (cap : q<2^w) (ne : q≠A+C)
    (large : 311≤j) (small : w≤26) (low : 3≤w)
    (ok : dillRun A C (2^w) 54 (w-3) 1 8=true) : False := by
  obtain ⟨z,legal,eq⟩ := yucca_strip ivy eight
  refine dill_word main (Nat.odd_iff.mpr (by omega)) cap ne ok ?_ ?_ legal eq
  · rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(w-3)=w by omega]
  rw [show (8:ℕ)=2^3 by decide,←pow_add]
  exact pow_dvd_pow 2 (by omega)

#print axioms dill_word
#print axioms dill_run

end FiveSeedForest
