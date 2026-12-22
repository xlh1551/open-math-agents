import IrisGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_easy (up : 0<u) (ue : u<e) (ug : u≤g) :
    2*u^2<(3*e+u)*g := by
  rw [sq,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*u<3*e+u) up).trans_le
    (Nat.mul_le_mul_left _ ug)

theorem iris_general (H : PeonyLower e d j h u q) (odd : Odd e)
    (legal : Ivy (d-1)) (near : (2^j-d)*2^h≤2*2^j) :
    2*u^2<(3*e+u)*(e+4-4*h) := by
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have high := H.high
  have hj := H.ha
  have lt := H.below
  have up : 0<u := by omega
  have res := (fern_ivy legal H.big odd H.dvd).1
  have ht := fern_lower H odd res near
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first
  let g := e+4-4*h
  by_cases large : u≤g
  · exact iris_easy up (by omega) large
  have strong := (fern_positive legal H.big odd H.dvd split eq).2
  have big : 1<q := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have : 0<2^u := by positivity
    omega
  let k := j+u+2-2*h
  have kg : 2*k=u+g := by unfold k g;omega
  have bg : 4*(j-h+1)+u=2*j+g := by unfold g;omega
  have sharp := fern_strict high hj lt res near
  have cap := gardenia_cap H odd sharp kg bg (by omega)
  obtain ⟨x,xp,S,ab⟩ := gardenia_initial big lt eq
  rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega] at ab
  exact iris_general_width S xp cap (ab.trans_lt sharp) strong (acacia_odd eq up) up split
    legal (by have := H.big;omega) (iris_inverse H) (by omega) kg bg

#print axioms iris_easy
#print axioms iris_general

end FiveSeedForest
