import UvulariaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem veronica_edge (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (edge : g=3) : 9*q≤8*2^m := by
  have split := H.witness.lower.split
  have grade := H.grade
  have scale := H.scale
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q',h',bound,_⟩ := iris_equality D free fail (by omega)
  have eq : elmDistance (padicValNat 2 n) (2*bayWidth d)=u := by unfold elmDistance;omega
  rw [eq] at h' bound
  have same : q'=q := Nat.eq_of_mul_eq_mul_left (by have := H.witness.lower.big;omega : 0<d)
    (h'.first.symm.trans H.witness.lower.first)
  rw [same] at bound
  have sq : (2^m)^2=2^u*8 := by
    rw [←pow_mul,show m*2=u+3 by omega,pow_add]
    rfl
  by_contra! gt
  have lt := Nat.pow_lt_pow_left gt (by decide : (2:ℕ)≠0)
  nlinarith only [lt,bound,sq,Nat.zero_le (2^u)]

#print axioms veronica_edge

end FiveSeedForest
