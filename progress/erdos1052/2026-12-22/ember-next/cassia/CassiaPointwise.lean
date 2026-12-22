import CassiaCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem cassia_edge {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (eq : padicValNat 2 n+1=4*bayHeight d) : 131073≤bayHeight d := by
  have lb := basil_failure D free bad
  obtain ⟨_,_,_,_,_,_,edge⟩ := (iris_candidate D free).resolve_left (Nat.not_le.mpr bad)
  obtain ⟨_,_,phase,_⟩ := edge eq
  by_contra! hi
  obtain ⟨k,p,row⟩ := cassia_table (by omega) (by omega) phase
  obtain ⟨_,_,m1,m2,_⟩ := gardenia_equality D free bad eq
  obtain ⟨m0,hp,_⟩ := camellia_leaf D free
  exact cassia_trial D free bad (by omega) hp m0 m1 m2 row

theorem cassia_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    524288≤padicValNat 2 n := by
  obtain ⟨_,_,_,_,_,early,_⟩ := (iris_candidate D free).resolve_left (Nat.not_le.mpr bad)
  by_contra! small
  have eq := early small
  have := cassia_edge D free bad eq
  omega

theorem cassia_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n < 524288) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n) ≤ padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (cassia_failure D free bad)

#print axioms cassia_edge
#print axioms cassia_failure
#print axioms cassia_height

end FiveSeedForest
