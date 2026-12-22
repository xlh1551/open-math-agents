import FernGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_sharp (H : PeonyLower e d j h u q) (odd : Odd e)
    (res : d%8=1) (third : d%3=1) (legal : Ivy (d-1))
    (near : (2^j-d)*2^h≤2*2^j) :
    49*2^((u+1)/2)<32*q ∧
    (e+1=4*h → 7*2^(j-h)≤4*(2^j-d)) ∧
    (e=4*h+1 → 5*2^(j-h)≤4*(2^j-d)) := by
  let D := 2^j-d
  let t := (u+1)/2
  let X := 2^(j-h)
  have low : X≤D := H.low
  have height := fern_lower H odd res near
  have par := Nat.odd_iff.mp odd
  have split := H.split
  have high := H.high
  have hj := H.ha
  have sum : d+D=2^j := Nat.add_sub_of_le H.below.le
  have base : d+D=2^h*X := by unfold X;rw [sum,←pow_add,Nat.add_sub_of_le hj]
  have bits := fern_digits legal H.big high base low (show X=2^(j-h) from rfl)
  have dv : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
  have small : 2^t≤2^u := Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have sq : (2^t)^2=2*2^u := by rw [←pow_mul,show t*2=u+1 by unfold t;omega,pow_succ']
  have no (short : 32*D<49*X) (upper : 2048*2^u*(D+1)^2≤2401*2^t*2^j) : False := by
    have wide := (fern_round (j-h) res low sum dv short).1
    exact fern_contra (fern_cap H.first sum (by positivity) small (by have := H.big;omega) upper)
      sq (fern_exclude H odd res third legal wide)
  have z : 0<X := by unfold X;positivity
  rcases (show e+1=4*h ∨ e=4*h+1 ∨ 4*h+3≤e by omega) with eq|eq|late
  · have link : 2*2^u*X^2=2^t*2^j := by
      unfold X
      rw [←pow_succ',←pow_mul,←pow_add,←pow_add,show u+1+(j-h)*2=t+j by unfold t;omega]
    have large : 7*X≤4*D := by
      by_contra! short
      have upper := bits.1 short
      have bd := Nat.pow_le_pow_left (fern_round (j-h) res low sum dv upper).2.1 2
      exact no upper (by unfold X D at *;nlinarith only [link,Nat.mul_le_mul_left (2^u) bd])
    refine ⟨fern_jump H.first sum ?_,fun _ => large,by omega⟩
    unfold X D at *;nlinarith only [link,Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left large 2)]
  · have link : 2^u*X^2=2^t*2^j := by
      unfold X
      rw [←pow_mul,←pow_add,←pow_add,show u+(j-h)*2=t+j by unfold t;omega]
    have large : 5*X≤4*D := by
      by_contra! short
      have upper := bits.2 short
      have tight : 32*D<49*X := by omega
      have bd := Nat.pow_le_pow_left ((fern_round (j-h) res low sum dv tight).2.2 upper) 2
      exact no tight (by unfold X D at *;nlinarith only [link,Nat.mul_le_mul_left (2^u) bd,Nat.zero_le (2^u*(2^(j-h))^2)])
    refine ⟨fern_jump H.first sum ?_,by omega,fun _ => large⟩
    unfold X D at *;nlinarith only [link,Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left large 2),Nat.zero_le (2^u*(2^(j-h))^2)]
  have link : 2*2^t*2^j≤2^u*X^2 := by
    unfold X
    rw [←pow_succ',←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  refine ⟨fern_jump H.first sum ?_,by omega,by omega⟩
  unfold X D at *;nlinarith only [link,Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left low 2),Nat.zero_le (2^u*(2^(j-h))^2)]

#print axioms fern_sharp

end FiveSeedForest
