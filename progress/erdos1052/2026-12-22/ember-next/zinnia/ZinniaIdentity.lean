import ZinniaNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_identity (H : Zinnia u i w q C X y z) :
    y^2+q^2*z+2^i*z*(2^i*z+2*y)=4*2^u*z+q*2^w*X^2 := by
  have lin := H.linear
  have m1 := congrArg (fun t : ℕ => t^2) lin
  have m2 := congrArg (fun t : ℕ => t*z) H.square
  have m3 := congrArg (fun t : ℕ => t*X^2) H.tail
  have m4 := congrArg (fun t : ℕ => t*(2*y)) lin
  nlinarith only [m1,m2,m3,m4]

theorem zinnia_rewrite (H : Zinnia u i w q C X y z) :
    y^2+q^2*z+4*2^u*q*2^w+2^i*z*(2^i*z+2*y)=
      4*2^u*z+q^3*2^w+4*2^i*q*y*2^w := by
  nlinarith only [zinnia_identity H,congrArg (fun t : ℕ => q*2^w*t) H.square]

theorem zinnia_parity (H : Zinnia u i w q C X y z) :
    z%2=1 ∧ y%2=1 ∧ ∃r : ℕ,r%2=1 ∧ 2^i*z*(2^i*z+2*y)=2^(i+1)*r := by
  have cm : C^2%2=1 := by rw [sq,Nat.mul_mod,H.child]
  have xm : X*C%2=1 := by rw [Nat.mul_mod,H.shifted,H.child]
  have two : 2≤ i := by have := H.big;have := H.ge;omega
  have dw := dvd_mul_of_dvd_right (dvd_pow_self 2 H.wide.ne') q
  have dz := dvd_mul_of_dvd_left (dvd_pow_self 2 (show i≠0 by omega)) z
  have := H.tail
  have := H.linear
  have zo : z%2=1 := by omega
  have yo : y%2=1 := by omega
  obtain ⟨r,hr⟩ := pow_dvd_pow 2 two
  refine ⟨zo,yo,z*(2*r*z+y),?_,?_⟩
  · rw [Nat.mul_mod,zo,show (2*r*z+y)%2=1 by rw [mul_assoc];omega]
  · rw [pow_succ,hr];ring

#print axioms zinnia_identity
#print axioms zinnia_rewrite
#print axioms zinnia_parity

end FiveSeedForest
