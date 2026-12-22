import IrisCube

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_count (S : IrisTerminal u q m a b t)
    (legal : Ivy (d-1)) (dp : 0<d) (oq : Odd q)
    (inv : q*d ≡ 1 [MOD 2^u]) (cap : 4*q^2≤25*2^u)
    (size : 1+a*b≤10*4^n) (np : 0<n) : u≤6*n+12 := by
  rw [S.link] at size
  by_cases far : 3*m+3≤u
  · have large : 16≤10*4^n := by
      have := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤n from np)
      omega
    have cube := iris_cube S legal dp oq inv far size large
    have sharp : 4*2^u≤25*(10*4^n)^3 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^u)
      nlinarith only [cube,Nat.mul_le_mul_right ((10*4^n)^3) cap]
    rw [mul_pow,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,
      show 2*(n*3)=6*n by omega] at sharp
    by_contra! no
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 6*n+13≤u by omega)
    rw [pow_add] at pw
    have : 0<2^(6*n) := by positivity
    omega
  have lt : 2^m<2^(2*n+4) := by
    apply (Nat.le_mul_of_pos_right _ S.tp).trans_lt
    apply size.trans_lt
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    have : 0<4^n := by positivity
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  omega

theorem iris_distance (jform : j=n*u+w) (split : e=2*j+u) (bd : u≤6*n+12) :
    u^2+6*w≤3*e+9*u := by
  nlinarith only [jform,split,Nat.mul_le_mul_right u bd]

#print axioms iris_count
#print axioms iris_distance

end FiveSeedForest
