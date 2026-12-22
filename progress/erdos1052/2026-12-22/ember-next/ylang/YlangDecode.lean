import YlangScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ylang_first (one : YlangRow e d s r q k z) (two : YlangRow f x s r p l z)
    (step : e ≡ f [MOD 2^a]) (room : a ≤ s)
    (low : (d-1)%2^(min a r+1)=(x-1)%2^(min a r+1))
    (key : ylangKey r a k=ylangKey r a l) : k=l := by
  have eq := (ylang_transfer one two (show min a r+1 ≤ s+r by have := one.far; omega)).mp low
  have step' := step.of_dvd (pow_dvd_pow 2 (min_le_left a r))
  have same := eq.trans (ylang_even step' two.mod4).symm
  unfold ylangKey at key
  exact Nat.ext_div_modEq (Nat.add_left_cancel key) (Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr one.odd).pow_right (min a r+1)).symm same)

theorem ylang_second (one : YlangRow (E+D*i) d s r q k z) (two : YlangRow (E+D*l) x s r p k z)
    (step : YlangStep D a) (room : a+j ≤ s)
    (high : (d-1)/2^(a+1)%2^j=(x-1)/2^(a+1)%2^j) : i ≡ l [MOD 2^j] := by
  have far := one.far
  have low := (ylang_transfer one two (show a+1 ≤ s+r by omega)).mpr
    (ylang_even (ylang_step_low step E i l) one.mod4)
  exact ylang_cancel step one.mod4
    ((ylang_transfer one two (show a+1+j ≤ s+r by omega)).mp (ylang_extend low high))

#print axioms ylang_first
#print axioms ylang_second

end FiveSeedForest
