import FernFloor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_strict (high : 3≤h) (hj : h≤j) (below : d<2^j)
    (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j) : 2^j-d<2^(j-h+1) := by
  have le : 2^j-d≤2^(j-h+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^h)
    rw [←pow_add,show j-h+1+h=j+1 by omega,pow_succ']
    exact near
  have := dvd_pow_self 2 (by omega : j≠0)
  have := dvd_pow_self 2 (by omega : j-h+1≠0)
  omega

theorem fern_slack (small : D<K) (pos : 0<B) (low : Q≤2*B) :
    B*D^2+1+Q*D≤B*K^2 := by
  have jump := Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show D+1≤K from small) 2)
  nlinarith only [jump,Nat.mul_le_mul_right D low,pos]

theorem fern_lower (H : PeonyLower e d j h u q) (odd : Odd e) (res : d%8=1)
    (near : (2^j-d)*2^h≤2*2^j) : 4*h≤e+1 := by
  by_contra! bad
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have hj := H.ha
  have lt := H.below
  have sharp := fern_strict H.high hj lt res near
  let t := (u+1)/2
  have le : 2^t≤2*2^u := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have step : 2^u*(2^(j-h+1))^2≤2^t*2^j := by
    rw [←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have slack := (fern_slack sharp (by positivity : 0<2^u) le).trans step
  rw [H.first] at slack
  have sub : q≤2^t := by
    apply Nat.le_of_mul_le_mul_left _ (by have := H.big;omega : 0<d)
    have link : 2^t*2^j=2^t*(2^j-d)+d*2^t := by
      rw [mul_comm d,←mul_add,Nat.sub_add_cancel lt.le]
    omega
  have z := Nat.pow_le_pow_left sub 2
  rw [←pow_mul,show t*2=u+1 by unfold t;omega,pow_succ' 2 u] at z
  exact (fern_lower_disc H odd res).not_ge z

#print axioms fern_strict
#print axioms fern_slack
#print axioms fern_lower

end FiveSeedForest
