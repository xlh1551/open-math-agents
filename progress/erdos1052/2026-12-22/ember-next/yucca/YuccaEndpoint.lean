import YuccaGeneral

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yucca_endpoint {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    (e+1=4*h ∨ e<524288) → 4*h+Nat.log 2 e≤e+15 ∨ 2*j+53≤e := by
  intro e j h small
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have edge := small.elim id ((iris_candidate D free).resolve_left ok).2.2.2.2.2.1
  obtain ⟨side,ou,q,H⟩ := yucca_edge_case D free (Nat.lt_of_not_ge ok) edge
  have bound := yucca_long H ou
  right
  change 2*bayWidth d+53≤padicValNat 2 n
  omega

theorem yucca_early {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (low : padicValNat 2 n<524288) (near : padicValNat 2 n≤2*bayWidth d+52) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  (yucca_endpoint D free (Or.inr low)).resolve_right (by omega)

#print axioms yucca_endpoint
#print axioms yucca_early

end FiveSeedForest
