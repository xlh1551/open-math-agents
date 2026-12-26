import DaphnePrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def dphF (A : ℕ) := 5*A^2+1-2*A
def dphG (A : ℕ) := 4*A^2+2-2*A

theorem dph_error (ap : 4≤A) :
    dphF A+2*A=5*A^2+1 ∧ dphG A+2*A=4*A^2+2 ∧ 1≤dphG A ∧ dphG A≤dphF A := by
  have bound : A≤A^2 := by nlinarith
  unfold dphF dphG
  omega

theorem dph_identity (ap : 4≤2^a) :
    (dphT a)^2=4*(2^a)^3*dphU a+dphF (2^a) ∧
    2*dphT a=4*(2^a)^3+dphG (2^a) := by
  obtain ⟨ef,eg,_⟩ := dph_error ap
  have eq : dphT a+2^a=2*(2^a)^3+2*(2^a)^2+1 := by
    have base : 2*(2^a)^2+2*2^a-1+1=2*(2^a)^2+2*2^a := by omega
    unfold dphT
    nlinarith only [congrArg (2^a*·) base]
  constructor
  · unfold dphU
    nlinarith only [congrArg (fun z : ℕ => z^2) eq,congrArg (2^a*·) eq,ef]
  nlinarith only [eq,eg]

structure DphSquare (P C F G b v : ℕ) : Prop where
  bound : b<P
  lo : P^2*F+C*P*v+(b+1)^2<C*P*(b+1)+P*G*(b+1)
  hi : C*P*b+P*G*b<P^2*F+C*P*(v+1)+b^2

theorem dph_expand {P : ℕ} (sq : T^2=C*U+F) (tw : 2*T=C+G)
    (top : p+1+b=P*T) (bot : n+1+v=P*U) (bound : b<P)
    (lo : p^2<C*P*(n+1)) (hi : C*P*n<(p+1)^2) :
    DphSquare P C F G b v := by
  have low : p^2+2*P*T*(b+1)=(P*T)^2+(b+1)^2 := by
    rw [mul_assoc 2 P T,←top]
    ring
  have high : (p+1)^2+2*P*T*b=(P*T)^2+b^2 := by
    rw [mul_assoc 2 P T,←top]
    ring
  have ss := congrArg (P^2*·) sq
  have nn := congrArg (C*P*·) bot
  refine ⟨bound,?_,?_⟩
  · nlinarith only [low,lo,ss,nn,congrArg (P*(b+1)*·) tw]
  nlinarith only [high,hi,ss,nn,congrArg (P*b*·) tw]

theorem dph_frame (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m) :
    DphSquare (2^i) (4*(2^a)^3) (dphF (2^a)) (dphG (2^a))
      (dphB d a i) (dphV q m a i) := by
  have tp := R.tp
  have lb := R.lb
  have ap : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤a)
  obtain ⟨sq,tw⟩ := dph_identity ap
  obtain ⟨top,bot,bound,_⟩ := dph_bounds R deep
  have band := crn_band R (by omega : 3*a+1+i+1≤m) (by omega)
  have power : 2^(3*a+2+i)=4*(2^a)^3*2^i := by
    rw [show 3*a+2+i=2+a*3+i by omega,pow_add,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
  rw [show 3*a+1+i+1=3*a+2+i by omega,power] at band
  exact dph_expand sq tw top bot bound band.1 band.2

theorem dph_lower {P : ℕ} (S : DphSquare P C F G b v)
    (cost : k*C+G*(b+1)≤P*F) : v+k≤b := by
  by_contra! no
  have up := Nat.mul_le_mul_left (C*P) (show b+1≤v+k by omega)
  nlinarith only [S.lo,up,Nat.mul_le_mul_left P cost,Nat.zero_le ((b+1)^2)]

theorem dph_upper {P : ℕ} (S : DphSquare P C F G b v) (gp : 1≤G)
    (cost : P*F≤k*C) : b≤v+k := by
  by_contra! no
  have le : b≤P*G := S.bound.le.trans (by simpa using Nat.mul_le_mul_left P gp)
  have down := Nat.mul_le_mul_left (C*P) (show v+k+1≤b by omega)
  nlinarith only [S.hi,down,Nat.mul_le_mul_left P cost,Nat.mul_le_mul_right b le]

#print axioms dph_error
#print axioms dph_identity
#print axioms dph_expand
#print axioms dph_frame
#print axioms dph_lower
#print axioms dph_upper

end FiveSeedForest
