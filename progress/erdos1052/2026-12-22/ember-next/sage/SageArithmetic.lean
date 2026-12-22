import SageDeficit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sage_qscale (near : 3*D*V<8*C) (bd : 8*C*q≤9*D^2) :
    q*V^2<8*C := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8*C))
  have strict := Nat.pow_lt_pow_left near (by decide : (2:ℕ)≠0)
  nlinarith only [strict,Nat.mul_le_mul_right (V^2) bd]

theorem sage_qcap (near : 3*D*V<8*C) (first : D^2+B=d*q)
    (large : 11*C≤12*d) (bl : 8*B≤C) (dl : 4*C≤D^2) (dc : d<C) :
    1<q ∧ q*V^2<8*C := by
  have ql : 1<q := by
    by_contra! le
    have := Nat.mul_le_mul_left d le
    rw [mul_one] at this
    omega
  exact ⟨ql,sage_qscale near (by nlinarith only [Nat.mul_le_mul_right q large,first,bl,dl])⟩

theorem sage_delta (near : 3*D*V<8*C) (large : 11*C≤12*d)
    (rel : d*x=M*D+1) (low : 3≤M*D) :
    x*V<4*M := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (11*C))
  have lim : 3*d*x≤4*M*D := by nlinarith only [rel,low]
  nlinarith only [Nat.mul_le_mul_right (x*V) large,Nat.mul_le_mul_right V lim,
    Nat.mul_lt_mul_of_pos_left near (show 0<M by by_contra! h;rw [show M=0 by omega,zero_mul] at low;omega)]

#print axioms sage_qscale
#print axioms sage_qcap
#print axioms sage_delta

end FiveSeedForest
