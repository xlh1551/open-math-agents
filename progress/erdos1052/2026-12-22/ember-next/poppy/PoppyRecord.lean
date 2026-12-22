import PoppySquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure PoppyRecord (e d b s m z h u q x : ℕ) : Prop where
  low : 2^s≤e
  high : e<2^(s+1)
  split : b=if 2*e<3*2^s then 0 else 1
  ht : 4*h≤e+1
  gap : e+4≤4*h+s
  scale : 2*m+4*h=e+u+4
  ou : u%2=1
  odd : d%2=1
  oq : q%2=1
  cap : q≤2^m
  ox : x%2=1
  word : ∃ w : ℕ, z%2^m+w+1=2*2^m ∧ w^2<4*2^m*q ∧ 4*2^m*q<w^2+8*2^m
  big : ∀r : ℕ,8*r≤e+2*s → 2^r*(2*(2^m)^2)≤x
  eq : x^2+4*2^u=4*q*2^((e+u)/2)+q^2
  link : ∃ P : ℕ, (P=1 ∨ P=2^u) ∧ 2*P*d+x=2*2^((e+u)/2)+q

theorem poppy_small (H : PoppyRecord e d b s m z h u q x) :
    4*2^u<(2^m)^2 := by
  have := H.scale
  have := H.ht
  rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem poppy_close (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : 2*f<3*e := by
  have := H.low
  have hi := J.high
  rw [pow_succ] at hi
  have a := H.split
  have c := J.split
  split at a <;> split at c <;> omega

theorem poppy_quotient (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : q=p := by
  obtain ⟨w,a,c,k⟩ := H.word
  obtain ⟨w',a',c',k'⟩ := J.word
  rw [show w'=w by omega] at c' k'
  exact orchid_odd c k c' k' H.oq J.oq

#print axioms poppy_small
#print axioms poppy_close
#print axioms poppy_quotient

end FiveSeedForest
