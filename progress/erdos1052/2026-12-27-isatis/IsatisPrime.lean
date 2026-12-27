import IsatisRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ist_prime_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    2*bayWidth d+49≤padicValNat 2 n := by
  have far : 2*bayWidth d+Nat.log 2 (padicValNat 2 n)+3≤padicValNat 2 n := by
    by_contra! close
    exact bad.not_ge (istPrior_jade_range D free ep (Or.inl (by omega)))
  have dist := ist_distance D free bad
  have res : padicValNat 2 n%6=1 := D.residue
  by_contra! small
  have eq : padicValNat 2 n-2*bayWidth d=47 := by omega
  obtain ⟨large,_,_,_,_,_,phase,_⟩ := (gardenia_data D free).resolve_left bad.not_ge
  have grade : padicValNat 2 n=4*bayHeight d+27 := by omega
  have shift := jasmine_height D free bad
  have short : padicValNat 2 n-2*bayWidth d≤Nat.log 2 (padicValNat 2 n)+4 := by omega
  have table := ((istPrior_xenon_range D free ep short).resolve_left bad.not_ge).2
  have seven : padicValNat 2 n%120=7 := by omega
  have dv : 5∣bayHeight d := by omega
  have hp := (camellia_leaf D free).2.1
  rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega

theorem ist_prime_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (near : padicValNat 2 n≤2*bayWidth d+48) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_prime_failure D free ep bad
  omega

#print axioms ist_prime_failure
#print axioms ist_prime_height

end FiveSeedForest
