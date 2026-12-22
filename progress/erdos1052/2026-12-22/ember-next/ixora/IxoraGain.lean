import IxoraExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

theorem ixora_gain (bad : PoppyBad e d) (half : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) (res : e ≡ c [MOD 2^((Nat.log 2 e+1)/2)]) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  obtain ⟨v,m,q,k,H⟩ := heather_record bad half sm
  have gap := H.dist
  rcases heather_alternative bad H res (by omega) (by omega) low with gain|⟨big,exactk⟩
  · exact gain
  have cp : 0<c := by
    have odd := H.odd
    have md := res.of_dvd (pow_dvd_pow 2 (by omega : 1≤(Nat.log 2 e+1)/2))
    change e%2=c%2 at md
    omega
  exact (ixora_exclude bad H exactk res cp big).elim

theorem ixora_suffix (bad : PoppyBad e d) (half : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) (low : e%2^((Nat.log 2 e+1)/2)≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 :=
  ixora_gain bad half sm (Nat.mod_modEq _ _).symm low

theorem ixora_height (D : Data n S) (free : CamelliaFree n S d)
    (half : (2:ℤ)^(padicValNat 2 n/2) ≡ r [ZMOD padicValNat 2 n]) (sm : |r|≤180) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    e%2^((s+1)/2)≤2^L →
    5*(e-2*bayWidth d+L)+455<5*s+18*Nat.log 2 s →
    4*bayHeight d+s≤e+15 := by
  intro e s low narrow
  by_contra! fail
  exact narrow.not_ge (ixora_suffix (d:=d) ⟨n,S,D,free,rfl,fail⟩ half sm low)

#print axioms ixora_gain
#print axioms ixora_suffix
#print axioms ixora_height

end FiveSeedForest
