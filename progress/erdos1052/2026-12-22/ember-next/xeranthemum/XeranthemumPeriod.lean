import XeranthemumFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xer_period (bad : PoppyBad e d) (room : XerRoom e d p)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (stop : a+v≤bayWidth d-bayHeight d) (hp : 0<p)
    (per : CrocusPeriodic x a v p) :
    XerLimits (bayWidth d-bayHeight d) (xerSpan e d p) a v := by
  obtain ⟨W,T,pos,odd,bound,tiny,other,dvd⟩ := crocus_remainder per hp
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  rcases which with rfl|rfl|eqx
  · exact xer_failure bad room pos odd bound tiny stop dvd
  · have big : 1<d := by obtain ⟨n,S,_,free,_⟩ := bad;exact free.1
    have eq : 2^bayWidth d-d+(d-1)+1=2^bayWidth d := by omega
    exact xer_failure bad room pos odd bound other stop (crocus_complement eq (by omega) dvd)
  · subst x
    have eq : ((2^bayWidth d-d:ℕ):ℤ)+d=2^bayWidth d := by
      exact_mod_cast Nat.sub_add_cancel hi.le
    have id : W*((2^bayWidth d-d:ℕ):ℤ)-(-T) = W*2^bayWidth d-(W*d-T) := by
      linear_combination W*eq
    apply xer_failure bad room pos odd bound (T := -T) (by rwa [abs_neg]) stop
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) dvd

#print axioms xer_period

end FiveSeedForest
