import EndiveData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem endive_gap (H : EndiveRecord e d j h u g m t f x q) :
    (e%4=1 ∧ (g=u+14 ∨ g=u+16)) ∨
    (e%4=3 ∧ (g=u+4 ∨ g=u+12)) ∨ u+18≤g := by
  have sc := H.scale
  have off := H.offset
  by_cases small : t≤9
  · have cases := H.cases small
    unfold EndiveCases at cases
    omega
  omega

theorem endive_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    4*h+2*j≤2*e ∧ (e%4=1 → 4*h+2*j+10≤2*e) ∧
      (e%4=3 → 4*h+2*j=2*e ∨ 4*h+2*j+8=2*e ∨ 4*h+2*j+14≤2*e) := by
  intro e j h
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have step := endive_gap H
  have grade := H.grade
  unfold elmDistance at step
  omega

#print axioms endive_gap
#print axioms endive_width

end FiveSeedForest
