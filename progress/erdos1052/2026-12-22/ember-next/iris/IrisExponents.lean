import IrisEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_exponents (S : IrisTerminal u q m a b t)
    (legal : Ivy (d-1)) (dp : 0<d) (oq : Odd q) (inv : q*d ≡ 1 [MOD 2^u])
    (ax : a<2^A) (bx : b<2^C) :
    m<A+C ∧ (3≤m → 3*m+3≤u → 2*m<A+C+2*A) := by
  have ap := S.ap
  have tp := S.tp
  have size : 2^m*t<2^(A+C) := by
    rw [←S.link,pow_add]
    nlinarith only [ap,Nat.zero_le b,Nat.mul_le_mul (show a+1≤_ from ax) (show b+1≤_ from bx)]
  have fit := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp
    ((Nat.le_mul_of_pos_right _ tp).trans_lt size)
  refine ⟨fit,?_⟩
  intro large far
  have obs := iris_obstruction S legal dp oq inv large far
  apply (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [two_mul m,pow_add,pow_add,mul_comm 2 A,pow_mul]
  apply (Nat.mul_lt_mul_of_pos_left obs (by positivity : 0<2^m)).trans
  rw [←mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le size (Nat.pow_le_pow_left ax.le 2) (by positivity)

theorem iris_middle (up : 0<u) (gp : 3≤g)
    (mw : m≤w) (lo : m<(n+1)*g) (mid : u≤3*m+2) :
    u^2<((3*n+2)*u+3*w)*g := by
  have bound : u+1≤3*((n+1)*g) := by omega
  have ng : g≤(n+1)*g := by rw [add_mul,one_mul];omega
  have step := Nat.mul_le_mul_right g (show u≤3*w+2 by omega)
  have ps : (u-1)*(3*((n+1)*g)-u-1)≥0 := Nat.zero_le _
  have lift : (u-1+1)*(3*((n+1)*g)-u-1+1)=u*(3*((n+1)*g)-u) := by
    rw [Nat.sub_add_cancel up,Nat.sub_add_cancel (by omega)]
  have aux : 3*((n+1)*g)≤u*(3*((n+1)*g)-u)+1 := by
    nlinarith only [lift,ps,Nat.sub_add_cancel up,
      Nat.sub_add_cancel (show 1≤3*((n+1)*g)-u by omega),Nat.sub_add_cancel (show u≤3*((n+1)*g) by omega)]
  rw [Nat.mul_sub] at aux
  have nn := Nat.mul_le_mul_left u (show u≤3*((n+1)*g) by omega)
  have eq := Nat.sub_add_cancel nn
  nlinarith only [aux,eq,step,gp,ng]

#print axioms iris_exponents
#print axioms iris_middle

end FiveSeedForest
