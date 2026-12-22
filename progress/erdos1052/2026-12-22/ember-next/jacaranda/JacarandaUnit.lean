import JacarandaSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

theorem jacaranda_early (H : HeatherRecord e d j h u v m q k r)
    (small : Nat.log 2 e<8224) (L : ℕ) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+437 := by
  have low : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by have := H.large;omega)
  have lim : Nat.log 2 (Nat.log 2 e)<14 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
  have := H.dist
  omega

theorem jacaranda_alternative (bad : PoppyBad e d) (H : HeatherRecord e d j h u v m q k r)
    (res : e ≡ c [MOD 2^w]) (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2) (low : c≤2^L) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+437 ∨
      (8224≤Nat.log 2 e ∧ c*k=2*r.natAbs^2) := by
  by_cases early : Nat.log 2 e<8224
  · exact Or.inl (jacaranda_early H early L)
  rcases heather_choice bad H res (by omega) short with high|eq
  · exact Or.inl (jacaranda_signed H (quinoa_path bad) (by decide : 1%2=1)
      (by rw [one_mul];exact res : 1*e ≡ c [MOD 2^w]) wide short low (by rwa [mul_one]))
  exact Or.inr ⟨by omega,eq⟩

theorem jacaranda_unit (bad : PoppyBad e d) (half : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) (res : e ≡ c [MOD 2^((Nat.log 2 e+1)/2)]) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 := by
  obtain ⟨v,m,q,k,H⟩ := heather_record bad half sm
  have gap := H.dist
  rcases jacaranda_alternative bad H res (by omega) (by omega) low with gain|⟨big,exactk⟩
  · exact gain
  have cp : 0<c := by
    have odd := H.odd
    have md := res.of_dvd (pow_dvd_pow 2 (by omega : 1≤(Nat.log 2 e+1)/2))
    change e%2=c%2 at md
    omega
  exact (ixora_exclude bad H exactk res cp big).elim

theorem jacaranda_suffix (bad : PoppyBad e d) (half : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) (low : e%2^((Nat.log 2 e+1)/2)≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 :=
  jacaranda_unit bad half sm (Nat.mod_modEq _ _).symm low

theorem jacaranda_height (D : Data n S) (free : CamelliaFree n S d)
    (half : (2:ℤ)^(padicValNat 2 n/2) ≡ r [ZMOD padicValNat 2 n]) (sm : |r|≤180) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    e%2^((s+1)/2)≤2^L →
    5*(e-2*bayWidth d+L)+437<5*s+18*Nat.log 2 s →
    4*bayHeight d+s≤e+15 := by
  intro e s low narrow
  by_contra! fail
  exact narrow.not_ge (jacaranda_suffix (d:=d) ⟨n,S,D,free,rfl,fail⟩ half sm low)

#print axioms jacaranda_early
#print axioms jacaranda_alternative
#print axioms jacaranda_unit
#print axioms jacaranda_suffix
#print axioms jacaranda_height

end FiveSeedForest
