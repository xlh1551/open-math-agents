import NerineDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem nerine_period (odd : Odd e) (dv : d∣2^e+1)
    (near : 2^j<2*d) (large : 361≤e) (close : 32*elmDistance e (2*j)<e) :
    orderOf (-2 : ZMod d)=e := by
  let k := orderOf (-2 : ZMod d)
  have ke : k∣e := index_order odd dv
  have ko := odd.of_dvd_nat ke
  have hit : d∣2^k+1 := by
    have pow : (-2 : ZMod d)^k=1 := pow_orderOf_eq_one _
    rw [ko.neg_pow] at pow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -pow
  change k=e
  by_contra no
  obtain ⟨r,eq⟩ := ke
  have ro := Nat.odd_iff.mp (odd.of_dvd_nat (show r∣e from eq ▸ dvd_mul_left _ _))
  have three : 3≤r := by
    by_contra! low
    rw [show r=1 by omega,mul_one] at eq
    omega
  have third : 3*k≤e := by rw [eq,mul_comm];exact Nat.mul_le_mul_left _ three
  unfold elmDistance at close
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+2≤j by omega)
  rw [pow_add] at bound
  have one : 0<2^k := by positivity
  have := Nat.le_of_dvd (by omega : 0<2^k+1) hit
  omega

#print axioms nerine_period

end FiveSeedForest
