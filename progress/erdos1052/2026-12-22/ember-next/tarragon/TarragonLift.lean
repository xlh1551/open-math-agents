import Mathlib.NumberTheory.Multiplicity
import SaffronObstruction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem tarragon_lift (rp : r.Prime) (odd : r≠2) (lp : 0<l)
    (dvd : r∣2^l-1) (tp : 0<T) :
    padicValNat r (2^(l*T)-1)=padicValNat r (2^l-1)+padicValNat r T := by
  let _ : Fact r.Prime := ⟨rp⟩
  have aux : ¬r∣2^l := fun h => odd
    ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have step := padicValNat.pow_sub_pow (rp.odd_of_ne_two odd) high dvd aux tp.ne'
  rw [one_pow,←pow_mul] at step
  exact step

theorem tarragon_odd (odd : Odd Q) (rp : r.Prime) (dvd : r∣Q) : r≠2 := by
  intro h
  subst r
  exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dvd)

#print axioms tarragon_lift
#print axioms tarragon_odd

end FiveSeedForest
