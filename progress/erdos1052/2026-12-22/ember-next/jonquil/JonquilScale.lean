import JonquilPlus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_scale (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (lt : v<t) (sq : q=2^(2*bayWidth d-e)+(2^v-1)^2) :
    m=2*bayWidth d-e+2 ∧ t%2=0 := by
  have ht := H.time
  have cap := Nat.pow_lt_pow_right (by decide : 1<2)
    (show v*2<2*bayWidth d-e by omega)
  rw [pow_mul] at cap
  have tq := Nat.pow_le_pow_left (Nat.sub_le (2^v) 1) 2
  have bot := H.bot
  have hi : m≤2*bayWidth d-e+2 := by
    by_contra! no
    have lim := Nat.pow_le_pow_right (by decide : 0<2)
      (show 2*bayWidth d-e+3≤m by omega)
    rw [pow_add] at lim
    omega
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨frame,extra,_⟩ := endive_width D free fail upper
  have sc := H.scale
  have oe : padicValNat 2 n%6=1 := D.residue
  have ne : padicValNat 2 n%4≠1 := fun h => by have := extra h;omega
  constructor <;> omega

theorem jon_close (big : 5≤v) :
    3*2^(2*v)+4<4*(2^v-1)^2 ∧ (2^v-1)^2<2^(2*v) := by
  have hi : 32≤2^v := Nat.pow_le_pow_right (by decide : 0<2) big
  have line : 2^v=2^v-1+1 := by omega
  rw [mul_comm 2 v,pow_mul]
  generalize 2^v=V at *
  constructor <;> nlinarith only [hi,line,congrArg (· ^ 2) line]

#print axioms jon_scale
#print axioms jon_close

end FiveSeedForest
