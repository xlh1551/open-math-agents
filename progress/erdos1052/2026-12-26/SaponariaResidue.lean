import SaponariaLate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_tail (L : Ivy z) (k : ℕ) (one : z/2^k%4=1) :
    z/2^k%15=1 := by
  have yp : endiveDigit (z/2^(k+1)%15)=true := endive_digit L _
  have yq : endiveDigit (z/2^(k+2)%15)=true := endive_digit L _
  rw [pow_succ,←Nat.div_div_eq_div_mul] at yp
  rw [pow_add,←Nat.div_div_eq_div_mul,show (2:ℕ)^2=4 by decide] at yq
  have h := (pav_double yq yp (by omega)).2
  omega

theorem spn_modfour (H : EndiveRecord e d j h u g m t f x q)
    (nt : jsnBottom q m t%4=3) : pavY d m t%15=1 := by
  have off := H.offset
  have ou := H.ou
  have ux := H.ux
  have fm : f%2=1 := by
    have dv : 2∣2^e := dvd_pow_self 2 (by have := H.large;omega : e≠0)
    have dm : d%2=1 := by have := H.eight;omega
    have mod := congrArg (· % 2) H.main.df
    rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv] at mod
    exact mod
  have sh := nerine_shift H.main (show j-x=m-t+1 by omega)
  rw [pow_one] at sh
  have div : 2∣2^(x+1) := dvd_pow_self 2 (by omega : x+1≠0)
  unfold pavY
  apply spn_tail H.band.legal
  unfold jsnBottom at nt
  omega

theorem spn_both (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (tr : t%4=3) (er : e%4=1)
    (line : jsnBottom q m t+pavC d (t-1)+1=3*2^(t-2)) :
    pavC d (t-1)%15=0 ∧ pavY d m t%15=0 := by
  have z := spn_zero bad H tp le_rfl (by have := H.offset;have := H.ou;omega) line
  have sh := spn_shift H tp
  rw [er,pow_one] at sh
  have cm := nerine_cycle (t-2)
  rw [show (t-2)%4=1 by omega,pow_one] at cm
  omega

#print axioms spn_tail
#print axioms spn_modfour
#print axioms spn_both

end FiveSeedForest
