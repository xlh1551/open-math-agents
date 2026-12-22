import IndigoAbove

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem indigo_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (large : 8≤a) (cp : 1≤c) (small : c≤15)
    (form : 2^a+c=padicValNat 2 n) (cl : c≤2^L) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j+2*a≤e+3 ∨ 2*j+2*a+4*h+38≤2*e+2*L) ∧
      (57≤a → 2*j+Nat.log 2 e+54+(a+1)%2≤e+2*L) := by
  intro e j h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep (Nat.lt_of_not_ge ok)
  have sp := H.witness.lower.split
  have grade := H.grade
  have cap := H.cap
  have res := D.residue
  have five : e%5≠0 := fun v => no_five_index D (Nat.dvd_of_mod_eq_zero v)
  have log := indigo_log (by omega) small form
  have hit := indigo_above H res five (lantana_near D free (Nat.lt_of_not_ge ok))
    large cp small form cl
  unfold e j h
  constructor
  · omega
  intro big
  have p : a%2=0 ∨ a%2=1 := by omega
  rcases p with z|z <;> omega

theorem indigo_shift {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (large : 57≤a)
    (left : padicValNat 2 n≤2^a+15) (right : 2^a≤padicValNat 2 n+15) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j+2*a≤e+3 ∨ 2*j+2*a+4*h+30≤2*e) ∧
      2*j+Nat.log 2 e+46≤e := by
  intro e j h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  have res := D.residue
  have dv : 2∣2^a := pow_dvd_pow 2 (by omega : 1≤a)
  unfold e j h
  rcases lt_or_ge (padicValNat 2 n) (2^a) with below|above
  · obtain ⟨c,form⟩ := Nat.exists_eq_add_of_le below.le
    obtain ⟨hit,shift⟩ := (hyssop_prime D free ep (by omega) (by omega) (by omega) form.symm
      (show c≤2^4 by omega)).resolve_left ok
    have := shift (by omega)
    omega
  obtain ⟨c,form⟩ := Nat.exists_eq_add_of_le above
  obtain ⟨hit,shift⟩ := (indigo_prime D free ep (by omega) (by omega) (by omega) form.symm
    (show c≤2^4 by omega)).resolve_left ok
  have := shift large
  omega

#print axioms indigo_prime
#print axioms indigo_shift

end FiveSeedForest
