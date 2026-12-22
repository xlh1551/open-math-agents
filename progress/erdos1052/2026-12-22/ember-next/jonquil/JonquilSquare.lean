import JonquilPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_square (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (v : ℕ) :
    (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^v)^2 ∧
    (q:ℤ)≠2^(2*bayWidth d-e)+(1+2^v)^2 := by
  rcases le_or_gt t v with le|lt
  · exact jon_high bad upper H le
  obtain ⟨minus,plus⟩ := jon_low bad upper H lt
  have pos : 1≤2^v := by exact (show 0<2^v by positivity)
  have cast : ((2^v-1:ℕ):ℤ)=2^v-1 := by rw [Nat.cast_sub pos];push_cast;rfl
  constructor
  · intro eq
    apply minus
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,cast,←neg_sq,neg_sub]
    exact_mod_cast eq
  intro eq
  rw [add_comm (1:ℤ)] at eq
  exact plus (by exact_mod_cast eq)

#print axioms jon_square

end FiveSeedForest
