import NigellaPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ}

def ngRoom (e u g : ℕ) := (3*e+u)*g-2*u^2+12*u

theorem ng_floor (up : 0<u) (s : e=2*j+u) :
    6*e<12*u*(j/u-1)+30*u := by
  have a := Nat.lt_mul_div_succ j up
  have b : j/u≤j/u-1+1 := by omega
  nlinarith only [s,a,Nat.mul_le_mul_left u b]

theorem ng_slack (gain : MuGain e j u g k q) (up : 0<u) (split : e=2*j+u)
    (close : 223*u<e) (qp : 0<Q) (wt : MuWeight (Q+1) Q q k g) :
    6*e<Q*ngRoom e u g+30*u ∧ 5*e<Q*ngRoom e u g := by
  let r := (j/u-1)/Q
  have partialBound := gain wt qp (ng_ratio qp (j/u-1))
  have save : 12*u*(r+1)<ngRoom e u g := by
    unfold ngRoom r
    rw [mul_add,mul_one]
    omega
  have bound : j/u-1<Q*(r+1) := Nat.lt_mul_div_succ _ qp
  have aux : 12*u*(j/u-1)<Q*ngRoom e u g := by
    nlinarith only [Nat.mul_lt_mul_of_pos_left bound (by positivity : 0<12*u),
      Nat.mul_lt_mul_of_pos_left save qp]
  have := ng_floor up split
  omega

theorem ng_auto (gain : MuGain e j u g k q) (up : 0<u) (split : e=2*j+u)
    (close : 223*u<e) (gp : 3≤g) :
    5*e<(2^g-1)*ngRoom e u g := by
  have p : 8≤2^g := Nat.pow_le_pow_right (by decide : 0<2) gp
  exact (ng_slack gain up split close (Q:=2^g-1) (by omega)
    (.inr ⟨by omega,rfl⟩)).2

theorem ng_lower (gain : MuGain e j u g k q) (up : 0<u) (split : e=2*j+u)
    (close : 223*u<e) (qp : 0<q) (cap : q<2^k) :
    5*e*(2^k-q)<2^k*ngRoom e u g := by
  let x := 2^k-q
  let Q := (2^k-1)/x
  have xp : 0<x := by unfold x;omega
  have rem : x*Q≤2^k-1 := Nat.mul_div_le _ _
  have above : 2^k-1<x*(Q+1) := Nat.lt_mul_div_succ _ xp
  have pos : 0<Q := Nat.div_pos (by unfold x;omega) xp
  have fitK : 2^k≤x*(Q+1) := by omega
  have wt : (Q+1)*q≤Q*2^k := by
    have hx : x+q=2^k := by unfold x;omega
    nlinarith only [fitK,hx,congrArg (Q*·) hx]
  have small := (ng_slack gain up split close pos (.inl wt)).2
  have fit : x*Q≤2^k := by omega
  change 5*e*x<_
  nlinarith only [Nat.mul_lt_mul_of_pos_right small xp,Nat.mul_le_mul_right (ngRoom e u g) fit]

#print axioms ng_floor
#print axioms ng_slack
#print axioms ng_auto
#print axioms ng_lower

end FiveSeedForest
