import SnowdropPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem snowdrop_fraction (bad : PoppyBad e d) (ep : e.Prime)
    (odd : A%2=1) (cp : 0<c) (small : c<A) (low : c≤2^L)
    (rep : A*e=2^a+c) (large : 574+5*(Nat.log 2 (12*A)+1)<18*Nat.log 2 (Nat.log 2 e)) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 := by
  obtain ⟨_,_,le⟩ := gorse_precision ep.one_lt odd cp small rep
  apply snowdrop_prime bad ep odd cp low _ large
  rw [rep]
  exact Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 le)

theorem snowdrop_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (odd : A%2=1) (cp : 0<c) (low : c≤2^L) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    A*e ≡ c [MOD 2^s] →
    574+5*(Nat.log 2 (12*A)+1)<18*Nat.log 2 s →
    5*(e-2*bayWidth d+L)+437<5*s+18*Nat.log 2 s →
    4*bayHeight d+s≤e+15 := by
  intro e s res large narrow
  by_contra! fail
  exact narrow.not_ge (snowdrop_prime (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep odd cp low res large)

#print axioms snowdrop_fraction
#print axioms snowdrop_height

end FiveSeedForest
