import OstaraLead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {K Q J : ℕ}

theorem pansy_estimate (head : 11*J<16*y) (lead : 15*K≤16*x)
    (yh : y<J) (top : x<K) (scale : Q*J=G*K)
    (left : 4*Q*y*(K+x)<4*K^2*E) (right : 4*K^2*E<4*Q*y*(K+x)+5*K^2) :
    5*G<4*E ∧ E≤2*G+1 := by
  have first := Nat.mul_le_mul head.le (by omega : 31*K≤16*(K+x))
  have second := Nat.mul_le_mul yh.le (by omega : K+x≤2*K)
  have scale' := congrArg (fun a : ℕ => a*K) scale
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=K^2)
    nlinarith only [Nat.mul_le_mul_left Q first,scale',left,Nat.zero_le (G*K^2)]
  have bound : 4*E<8*G+5 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=K^2)
    nlinarith only [Nat.mul_le_mul_left Q second,scale',right]
  omega

theorem pansy_last (H : Ostara x z T n k F b r y l a E) (G : ℕ) (ge : 2^b=2^a*G) :
    E≠2*G+1 := by
  have ar := H.ar
  have ob := H.ob
  have am : 2^a%15=1 := by rw [nerine_cycle,ar];rfl
  have gm : 2^b%15=G%15 := by rw [ge,Nat.mul_mod,am,one_mul,Nat.mod_mod]
  have valid := H.ht.valid 0 (by have := H.np;omega)
  rw [pow_zero,Nat.div_one] at valid
  have md := ostara_residue H
  have phase := nerine_cycle b
  rcases (by omega : b%4=1 ∨ b%4=3) with eq|eq <;>
    rw [eq] at phase <;> norm_num at phase <;> omega

#print axioms pansy_estimate
#print axioms pansy_last

end FiveSeedForest
