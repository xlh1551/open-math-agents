import SycamoreWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tamarisk_identity (first : 2^u*D^2+1=d*q)
    (eq : d=A+2^n*X) (gap : L+2*A=A^2*q)
    (time : 2*n=u+v) :
    d*(d+L)=2^u*(A^2*D^2+2^v*X^2) := by
  have pw : (2^n*X)^2=2^u*(2^v*X^2) := by
    rw [mul_pow,←pow_mul,mul_comm n 2,time,pow_add,mul_assoc]
  have dp : d^2+A^2=2*A*d+2^u*(2^v*X^2) := by rw [←pw,eq];ring
  have hit := congrArg (fun z => z*A^2) first
  have cost := congrArg (fun z => d*z) gap
  nlinarith only [dp,hit,cost]

theorem tamarisk_quotient {K : ℕ} (odd : Odd d) (id : d*(d+L)=2^u*K) :
    ∃ Y, d+L=2^u*Y ∧ d*Y=K := by
  have dv : 2^u∣d*(d+L) := ⟨K,id⟩
  have div := ((Nat.coprime_two_right.mpr odd).symm.pow_left u).dvd_of_dvd_mul_left dv
  obtain ⟨Y,eq⟩ := div
  rw [eq,mul_left_comm d] at id
  exact ⟨Y,eq,Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^u) id⟩

#print axioms tamarisk_identity
#print axioms tamarisk_quotient

end FiveSeedForest
