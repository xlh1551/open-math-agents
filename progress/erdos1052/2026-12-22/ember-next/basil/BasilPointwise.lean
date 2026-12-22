import BasilSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem basil_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    131072≤padicValNat 2 n := by
  by_contra! small
  obtain ⟨large,_,_,_,_,early,edge⟩ := (iris_candidate D free).resolve_left (Nat.not_le.mpr bad)
  have eq := early (by omega)
  obtain ⟨_,_,phase,_⟩ := edge eq
  obtain ⟨_,_,m1,m2,_⟩ := gardenia_equality D free bad eq
  obtain ⟨m0,hp,_⟩ := camellia_leaf D free
  exact basil_sieve (by omega) (by omega) phase hp m0 m1 m2

theorem basil_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n < 131072) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n) ≤ padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (basil_failure D free bad)

#print axioms basil_failure
#print axioms basil_height

end FiveSeedForest
