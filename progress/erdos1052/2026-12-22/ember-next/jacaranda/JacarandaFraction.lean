import JacarandaNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jacaranda_fraction (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (size : A≤127) (cp : 0<c) (small : c<A) (rep : A*e=2^a+c) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 := by
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨large,ap,room⟩ := gorse_precision ep.one_lt odd cp small rep
  have res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)] := by
    rw [rep]
    exact Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 (by omega))
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  obtain ⟨_,_,_,_,lo,_,mod3,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le.mpr fail)
  have oe : padicValNat 2 n%2=1 := by have := D.residue;omega
  have fit := gorse_nosmall H oe odd large size cp rep ap lo mod3
  have := H.dist
  exact jacaranda_record H ep path dp odd fit res low (by omega) (by omega)

theorem jacaranda_wagstaff (bad : PoppyBad e d) (ep : e.Prime) (rep : 3*e=2^a+1) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d)+437 :=
  jacaranda_fraction (L := 0) bad ep (by decide) (by decide) (by decide) (by decide) rep
    (by decide)

#print axioms jacaranda_fraction
#print axioms jacaranda_wagstaff

end FiveSeedForest
