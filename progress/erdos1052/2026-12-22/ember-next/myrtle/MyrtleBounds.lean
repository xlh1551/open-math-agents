import MyrtleProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_bounds (near : p<r) (pp : 0<p)
    (tp : 4≤T) (gt : g≤T) (br : 1≤B) (cr : 2*C≤p) (ap : 1≤A)
    (qt : 4*g*q≤X*r) (xt : X*T≤4*p) (sq : X^2=8*B*T)
    (lift : C*T^2≤2*A*p) :
    g*T*q+X*r*T+2*C*p<6*A*(p*r) ∧
    g*T*(1+B)+2*C*r*T^2+p*X<6*A*(p*r) := by
  have pw : p^2<p*r := by nlinarith only [Nat.mul_lt_mul_of_pos_left near pp]
  have big := Nat.mul_le_mul_right (p*r) ap
  have xr : X≤p := by
    have := Nat.mul_le_mul_left X tp
    omega
  constructor
  · nlinarith only [big,pw,Nat.mul_le_mul_right T qt,Nat.mul_le_mul_right r xt,
      Nat.mul_le_mul_right p cr]
  have m : g*T*(1+B)≤p^2 := by
    have a := Nat.mul_le_mul_left (g*T) br
    have b := Nat.mul_le_mul_right (B*T) gt
    have c := congrArg (· * T) sq
    have d := Nat.mul_le_mul_right X xt
    nlinarith only [a,b,c,d,Nat.mul_le_mul_left p xr]
  nlinarith only [big,pw,m,Nat.mul_le_mul_right r lift,Nat.mul_le_mul_left p xr]

theorem myrtle_upper (near : p≤r) (bp : 0<B) (rp : 0<r)
    (tp : 4≤T) (qt : 4*g*q≤X*r) (xt : X≤B*T) :
    g*T*q+X*r*T+2*B*p<g*T*(1+B)+2*B*r*T^2+p*X := by
  have bound := Nat.pow_le_pow_left tp 2
  nlinarith only [Nat.mul_le_mul_right T qt,Nat.mul_le_mul_right (r*T) xt,
    Nat.mul_le_mul_left B near,Nat.mul_le_mul_left (B*r) bound,
    show 0<B*r by positivity,Nat.zero_le (g*T*(1+B)),Nat.zero_le (p*X)]

#print axioms myrtle_bounds
#print axioms myrtle_upper

end FiveSeedForest
