import HyssopBelow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hyssop_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (large : 8≤a) (cp : 1≤c) (small : c≤15)
    (form : padicValNat 2 n+c=2^a) (cl : c≤2^L) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j+2*a≤e+1 ∨ 2*j+2*a+4*h+38≤2*e+2*L) ∧
      (56≤a → 2*j+Nat.log 2 e+56+a%2≤e+2*L) := by
  intro e j h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep (Nat.lt_of_not_ge ok)
  have sp := H.witness.lower.split
  have grade := H.grade
  have cap := H.cap
  have res := D.residue
  have log := hyssop_log (by omega) cp small form
  have hit := hyssop_below H res large cp small form cl
  unfold e j h
  constructor
  · omega
  intro big
  have p : a%2=0 ∨ a%2=1 := by omega
  rcases p with z|z <;> omega

theorem hyssop_shift {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (large : 56≤a) (cp : 1≤c) (small : c≤15)
    (form : padicValNat 2 n+c=2^a) :
    let e := padicValNat 2 n
    let j := bayWidth d
    4*bayHeight d+Nat.log 2 e≤e+15 ∨
      2*j+Nat.log 2 e+48≤e ∧ (c=1 → 2*j+Nat.log 2 e+57≤e) := by
  intro e j
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  have general := ((hyssop_prime D free ep (by omega) cp small form
    (show c≤2^4 by omega)).resolve_left ok).2 large
  unfold e j
  refine ⟨by omega,?_⟩
  intro one
  subst c
  have phase := hyssop_phase (by omega) form D.residue
  have special := ((hyssop_prime D free ep (by omega) cp small form
    (show 1≤2^0 by decide)).resolve_left ok).2 large
  omega

#print axioms hyssop_prime
#print axioms hyssop_shift

end FiveSeedForest
