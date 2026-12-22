import YuccaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yucca_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨ 2*j+39≤e := by
  intro e j h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨side,ou,q,H⟩ := yucca_prime_case D free ep (Nat.lt_of_not_ge ok)
  have bound := yucca_rule H ou (le_max_right _ _)
  right
  change 2*bayWidth d+39≤padicValNat 2 n
  omega

theorem yucca_prime_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (near : padicValNat 2 n≤2*bayWidth d+38) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  (yucca_prime D free ep).resolve_right (by omega)

#print axioms yucca_prime
#print axioms yucca_prime_range

end FiveSeedForest
