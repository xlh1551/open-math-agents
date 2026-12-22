import CrocusRemainder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crocus_period (bad : PoppyBad e d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (stop : a+v≤bayWidth d-bayHeight d) (hp : 0<p)
    (per : CrocusPeriodic x a v p) :
    5*v≤bayWidth d-bayHeight d+6*(elmDistance e (2*bayWidth d)+Nat.log 2 e+2*p+6)+2 ∧
    125*v<7*e+300*p := by
  obtain ⟨W,T,pos,odd,bound,tiny,other,dvd⟩ := crocus_remainder per hp
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  rcases which with rfl|rfl|eqx
  · exact crocus_failure bad pos odd bound tiny stop dvd
  · have big : 1<d := by obtain ⟨n,S,_,free,_⟩ := bad;exact free.1
    have eq : 2^bayWidth d-d+(d-1)+1=2^bayWidth d := by omega
    exact crocus_failure bad pos odd bound other stop (crocus_complement eq (by omega) dvd)
  · subst x
    have eq : ((2^bayWidth d-d:ℕ):ℤ)+d=2^bayWidth d := by
      exact_mod_cast Nat.sub_add_cancel hi.le
    have id : W*((2^bayWidth d-d:ℕ):ℤ)-(-T) = W*2^bayWidth d-(W*d-T) := by
      linear_combination W*eq
    apply crocus_failure bad pos odd bound (T := -T) (by rwa [abs_neg]) stop
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) dvd

theorem crocus_mismatch (bad : PoppyBad e d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (stop : a+v≤bayWidth d-bayHeight d) (hp : 0<p)
    (size : (e≤16*v ∧ 370*p≤e) ∨ (e≤17*v ∧ 850*p≤e)) :
    ∃ t : ℕ, t+p<v ∧ x.testBit (a+t)≠x.testBit (a+t+p) := by
  by_contra! agree
  have := (crocus_period bad which stop hp agree).2
  omega

open FiveNoFive FiveSuccessorCatalog

theorem crocus_height {S : Finset ℕ} (data : Data n S) (free : CamelliaFree n S d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (stop : a+v≤bayWidth d-bayHeight d) (hp : 0<p)
    (per : CrocusPeriodic x a v p)
    (size : 7*padicValNat 2 n+300*p≤125*v) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact size.not_gt (crocus_period ⟨n,S,data,free,rfl,fail⟩ which stop hp per).2

#print axioms crocus_period
#print axioms crocus_mismatch
#print axioms crocus_height

end FiveSeedForest
