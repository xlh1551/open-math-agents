import GorseException

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gorse_precision (ep : 1<e) (odd : A%2=1) (cp : 0<c) (small : c<A)
    (rep : A*e=2^a+c) : 3≤A ∧ 0<a ∧ Nat.log 2 e≤a := by
  have large : 3≤A := by omega
  have ge : e≤2^a := by
    have aux := Nat.mul_le_mul_right (A-1) (show 2≤e by omega)
    rw [Nat.mul_sub e A 1,mul_one] at aux
    have h := Nat.le_mul_of_pos_left e (by omega : 0<A)
    rw [mul_comm e A] at aux
    omega
  refine ⟨large,by by_contra! z;rw [show a=0 by omega,pow_zero] at ge;omega,?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    ((Nat.pow_log_le_self 2 (by omega : e≠0)).trans ge)

theorem gorse_fraction (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (size : A≤127) (cp : 0<c) (small : c<A) (rep : A*e=2^a+c) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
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
  exact gorse_prime_record H ep path dp odd fit res low (by omega) (by omega)

theorem gorse_wagstaff (bad : PoppyBad e d) (ep : e.Prime) (rep : 3*e=2^a+1) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d)+455 :=
  gorse_fraction (L := 0) bad ep (by decide) (by decide) (by decide) (by decide) rep
    (by decide)

theorem gorse_wagstaff_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (rep : 3*padicValNat 2 n=2^a+1) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    5*(e-2*bayWidth d)+455<5*s+18*Nat.log 2 s →
      4*bayHeight d+s≤e+15 := by
  intro e s narrow
  by_contra! fail
  exact narrow.not_ge (gorse_wagstaff (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep rep)

#print axioms gorse_precision
#print axioms gorse_fraction
#print axioms gorse_wagstaff
#print axioms gorse_wagstaff_height

end FiveSeedForest
