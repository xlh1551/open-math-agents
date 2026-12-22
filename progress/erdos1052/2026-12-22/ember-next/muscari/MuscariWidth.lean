import MuscariRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem mu_width (split : e=2*(n*u+w)+u) (large : 2*g<u)
    (side : (w=m ∧ J=(2*n+1)*g) ∨ (w+m=u ∧ J=(2*n+3)*g))
    (half : 2*m≤u) (small : m+2*r<(n+1)*g) (low : u+4*r+4≤2*m+J)
    (far : 3≤m → 3*m+3≤u → u+2*m+8*r<J+2*((n+1)*g)) :
    2*u^2+12*u*r<(3*e+u)*g := by
  have up : 0<u := by omega
  have eg := congrArg (· *g) split
  by_cases mid : u≤3*m+2
  · have bound : u+6*r+1≤3*((n+1)*g) := by omega
    have edge : u≤3*w+2 := by rcases side with h|h <;> omega
    nlinarith only [eg,Nat.mul_le_mul_right u bound,Nat.mul_le_mul_right g edge,large]
  have total : u+6*r<J+(n+1)*g := by
    by_cases big : 3≤m
    · have := far big (by omega)
      omega
    omega
  have weighted := Nat.mul_lt_mul_of_pos_right total up
  rcases side with ⟨_,h⟩|⟨h₁,h⟩
  · rw [h] at weighted
    nlinarith only [eg,weighted,Nat.zero_le (w*g)]
  have edge : 2*u≤3*w := by omega
  rw [h] at weighted
  nlinarith only [eg,weighted,Nat.mul_le_mul_right g edge]

theorem mu_terminal {x y z : ℤ} (S : RoseState u q w x y) (oq : Odd q)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (zp : 0<z)
    (xa : x.natAbs<2^A) (zc : z.natAbs<2^C) (wu : w<u)
    (one : 0<A) (two : 0<C)
    (left : 4*A+4*r+u=2*w+(2*n+1)*g) (right : 4*C+4*r+2*w=u+(2*n+3)*g)
    (split : e=2*(n*u+w)+u) (large : 2*g<u) :
    2*u^2+12*u*r<(3*e+u)*g := by
  have sum : A+C+2*r=(n+1)*g := by nlinarith only [left,right]
  obtain ⟨t,⟨mw,h⟩|⟨mw,h⟩⟩ := iris_terminal S wu.le oq id xp zp
  · obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv xa zc
    refine mu_width split large (m:=w) (J:=(2*n+1)*g)
      (.inl ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (fun big cut => ?_)
    have := far big cut
    omega
  obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv zc xa
  refine mu_width split large (m:=u-w) (J:=(2*n+3)*g)
    (.inr ⟨by omega,rfl⟩) (by omega) (by omega) (by omega) (fun big cut => ?_)
  have := far big cut
  omega

#print axioms mu_width
#print axioms mu_terminal

end FiveSeedForest
