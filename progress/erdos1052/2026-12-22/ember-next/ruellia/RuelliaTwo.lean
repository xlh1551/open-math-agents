import RuelliaPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_expand (form : C+A+b=N) (size : D+2*A=N) :
    C^2+2*b*N=N*D+(A+b)^2 := by
  rw [←form] at size ⊢
  nlinarith only [congrArg (· * (C+A+b)) size]

theorem rll_two (form : C+A+2=N) (size : D+2*A=N)
    (lp : N*H≤A^2) (up : (A+1)^2<N*(H+1))
    (lo : C^2<N*(s+2)) (hi : N*s<(C+1)^2) :
    D+H≤s+5 ∧ s+2≤D+H := by
  have x := rll_expand form size
  have y := rll_expand (show C+1+A+1=N by omega) size
  have v := Nat.pow_le_pow_left (show A≤A+2 by omega) 2
  have l : N*(D+H)<N*(s+6) := by
    rw [mul_add] at lo
    rw [mul_add,mul_add]
    omega
  have u : N*(s+2)<N*(D+H+1) := by
    rw [mul_add] at up
    simp only [mul_add,mul_one]
    omega
  have := Nat.lt_of_mul_lt_mul_left l
  have := Nat.lt_of_mul_lt_mul_left u
  omega

theorem rll_after (form : C+A+2=N) (size : D+2*A=N)
    (sq : A^2=N*H) (big : 32*A≤N) (pos : 0<A)
    (child : B≤2*C+1) (hi : 2*N*y<(B+1)^2) : y+4≤2*(D+H) := by
  have x := rll_expand (show C+1+A+1=N by omega) size
  have upper := hi.trans_le (Nat.pow_le_pow_left (show B+1≤2*(C+1) by omega) 2)
  have part : 2*(A+1)^2<2*(N*H)+N := by nlinarith only [sq,big,pos]
  have v : 2*N*(y+4)<2*N*(2*(D+H)+1) := by nlinarith only [x,upper,part]
  have := Nat.lt_of_mul_lt_mul_left v
  omega

theorem rll_short (form : C+A+2=N) (size : D+2*A=N)
    (sq : 2*A^2≤N) (big : 32*A≤N) (pos : 0<A)
    (hi : N*s<(C+1)^2) (old : D≤2*y+6)
    (step : 2*y≤s) (md : D%30=0) (yp : rllSum (y%15)) (sp : rllSum (s%15)) :
    False := by
  have x := rll_expand (show C+1+A+1=N by omega) size
  have part : (A+1)^2<N := by nlinarith only [sq,big,pos]
  have v : N*(s+2)<N*(D+1) := by rw [mul_add,mul_add];omega
  have := Nat.lt_of_mul_lt_mul_left v
  unfold rllSum at yp sp
  omega

#print axioms rll_expand
#print axioms rll_two
#print axioms rll_after
#print axioms rll_short

end FiveSeedForest
