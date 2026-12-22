import ReedData
import FiveNoFiveIndexShapes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem seven_index (bad : PoppyBad e d) (prime : p.Prime) (dvd : p∣e) : 1777≤p := by
  have no := reed_exclude bad
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  by_contra! low
  rcases middle_prime_index D prime dvd (by omega) with rfl|eq
  · exact no dvd
  omega

theorem seven_prime (bad : PoppyBad e d) (small : e<3157729) : e.Prime := by
  have no := reed_exclude bad
  have large := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  rcases binary_exponent_shapes D (by omega) small with prime|⟨p,_,_,eq⟩
  · exact prime
  exact (no ⟨p,eq⟩).elim

theorem seven_composite {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n<3157729) (np : ¬Nat.Prime (padicValNat 2 n)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact np (seven_prime (d:=d) ⟨n,S,D,free,rfl,fail⟩ small)

#print axioms seven_index
#print axioms seven_prime
#print axioms seven_composite

end FiveSeedForest
